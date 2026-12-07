"""Open one standalone worksheet in a private loopback editor."""
import argparse
from contextlib import contextmanager
import hashlib
import errno
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import secrets
import signal
from threading import Event, Lock
import subprocess
import tempfile
import sys

from grade import CONTRACTS
import webbrowser

from prepare import ROOT, PREREQUISITES


class WorksheetBusy(Exception):
    """Another process still owns this worksheet's write lock."""


@contextmanager
def worksheet_lock(path):
    # Keep the lock file separate because atomic worksheet saves replace its inode.
    with path.open("a+b") as stream:
        if os.name == "nt":
            import msvcrt
            stream.seek(0)
            try:
                msvcrt.locking(stream.fileno(), msvcrt.LK_LOCK, 1)
            except OSError as exc:
                if exc.errno in {errno.EACCES, errno.EAGAIN, errno.EDEADLK}:
                    raise WorksheetBusy from exc
                raise
        else:
            import fcntl
            fcntl.flock(stream.fileno(), fcntl.LOCK_EX)
        yield  # Closing the file releases the OS lock, including after exceptions.


def stop_check(process):
    if os.name == "posix":
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    elif process.poll() is None:
        subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"], capture_output=True)


class LabServer(ThreadingHTTPServer):
    # Join request threads after stopping their checks so each Popen context reaps its child.
    daemon_threads = False


def serve(unit, open_browser):
    starter = ROOT / f"docs/start/{unit}.lean"
    work = ROOT / ".workbook/browser"
    work.mkdir(parents=True, exist_ok=True)
    trial = work / f"Trial{unit}.lean"
    lock_path = work / f"{unit}.lock"
    with worksheet_lock(lock_path):
        try:
            with trial.open("xb") as f:
                f.write(starter.read_bytes())
        except FileExistsError:
            pass
    expected = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if f"version {expected}," not in version:
        raise SystemExit(f"lean-toolchain의 {expected} 버전이 필요합니다: {version}")
    secret = "/" + secrets.token_urlsafe(32)

    write_lock = Lock()
    lifecycle = Lock()
    stopping = Event()
    active = set()

    class Editor(BaseHTTPRequestHandler):
        timeout = 60

        def log_message(self, *args):
            pass

        def send(self, code, content, mime="application/json"):
            payload = content.encode()
            self.send_response(code)
            for key, value in {"Content-Type": mime + "; charset=utf-8", "Content-Length": str(len(payload)),
                               "Cache-Control": "no-store", "Referrer-Policy": "no-referrer",
                               "X-Frame-Options": "DENY", "X-Content-Type-Options": "nosniff",
                               "Content-Security-Policy": "default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'"}.items():
                self.send_header(key, value)
            self.end_headers()
            self.wfile.write(payload)

        def allowed(self, suffix, post=False):
            return (self.headers.get("Host") == address and self.path == secret + suffix
                    and (not post or self.headers.get("Origin") == "http://" + address))

        def do_GET(self):
            for suffix, asset, mime in [("/", "index.html", "text/html"), ("/lab.js", "lab.js", "text/javascript"),
                                        ("/lab.css", "lab.css", "text/css")]:
                if self.allowed(suffix):
                    return self.send(200, (ROOT / "tools/browser" / asset).read_text(encoding="utf-8"), mime)
            if self.allowed("/source"):
                content = trial.read_bytes()
                return self.send(200, json.dumps({"unit": unit, "version": expected, "source": content.decode(), "graded": unit in CONTRACTS,
                                                  "revision": hashlib.sha256(content).hexdigest()}))
            self.send(404, "{}")

        def do_POST(self):
            try:
                self.check_worksheet()
            except WorksheetBusy:
                self.send(423, "{}")

        def check_worksheet(self):
            grading = unit in CONTRACTS and self.allowed("/grade", post=True)
            if not (grading or self.allowed("/check", post=True)) or self.headers.get("Content-Type") != "application/json":
                return self.send(403, "{}")
            try:
                length = int(self.headers.get("Content-Length", 0))
                if not 0 < length <= 512_000:
                    return self.send(413, "{}")
                body = json.loads(self.rfile.read(length))
                content = body["source"].encode()
                revision = body["revision"]
            except (KeyError, ValueError, TypeError, AttributeError):
                return self.send(400, "{}")
            with write_lock, worksheet_lock(lock_path):
                if revision != hashlib.sha256(trial.read_bytes()).hexdigest():
                    return self.send(409, "{}")
                command = ([sys.executable, "-X", "utf8", str(ROOT / "tools/grade.py"), unit, str(trial)]
                           if grading else ["lean", str(trial)])
                with lifecycle:
                    if stopping.is_set():
                        return self.send(503, "{}")
                    with tempfile.NamedTemporaryFile(dir=work, delete=False) as f:
                        f.write(content)
                    os.replace(f.name, trial)
                    process = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE,
                                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
                                               start_new_session=os.name == "posix")
                    active.add(process)
                try:
                    with process:
                        try:
                            output, _ = process.communicate(timeout=45)
                            if not output:
                                output = "Lean 검사 통과" if process.returncode == 0 else f"Lean 종료 코드 {process.returncode}"
                        except subprocess.TimeoutExpired:
                            stop_check(process)
                            process.communicate()
                            output = "45초 제한에 도달했습니다. 수정본을 저장했습니다."
                finally:
                    with lifecycle:
                        active.discard(process)
            self.send(200, json.dumps({"diagnostic": output, "revision": hashlib.sha256(content).hexdigest()}))

    with LabServer(("127.0.0.1", 0), Editor) as server:
        address = f"127.0.0.1:{server.server_port}"
        url = "http://" + address + secret + "/"
        print(f"{trial}\n{url}", flush=True)
        if open_browser:
            webbrowser.open(url)
        def interrupt(_signum, _frame):
            raise KeyboardInterrupt

        previous = signal.signal(signal.SIGTERM, interrupt)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            with lifecycle:
                stopping.set()
                for process in active:
                    stop_check(process)
            signal.signal(signal.SIGTERM, previous)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="surrogateescape")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=sorted(p.stem for p in (ROOT / "docs/start").glob("*.lean")
                                              if p.stem not in PREREQUISITES))
    parser.add_argument("--no-open", action="store_true")
    args = parser.parse_args()
    serve(args.unit, not args.no_open)
