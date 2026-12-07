"""Exercise two normal HTTP submissions to the same private worksheet at shutdown."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import browser_lab


def post(url, source, revision):
    request = Request(url + "grade", data=json.dumps({"source": source, "revision": revision}).encode(),
                      headers={"Origin": url.rsplit("/", 2)[0], "Content-Type": "application/json"})
    try:
        response = urlopen(request, timeout=10)
    except HTTPError as error:
        response = error
    with closing(response):
        return response.status, json.load(response)


def wait_for(path):
    deadline = time.monotonic() + 5
    while not path.exists():
        if time.monotonic() >= deadline:
            raise AssertionError(f"{path.name} was not reached")
        time.sleep(0.01)


def serve_fixture(root):
    from threading import Lock

    class ObservedLock:
        def __init__(self):
            self.lock = Lock()

        def __enter__(self):
            if not self.lock.acquire(blocking=False):
                (root / "queued").touch()
                self.lock.acquire()

        def __exit__(self, *_):
            self.lock.release()

    locks = iter([ObservedLock(), Lock()])
    browser_lab.Lock = lambda: next(locks)
    browser_lab.ROOT = root
    browser_lab.serve("FirstProof", False)


@unittest.skipUnless(os.name == "posix", "Requires POSIX signals")
class BrowserWorksheetTest(unittest.TestCase):
    def test_grade_downloaded_utf8_file_under_ascii_locale(self):
        with tempfile.TemporaryDirectory() as directory:
            root = browser_lab.ROOT
            trial = Path(directory) / "TrialFirstProof.lean"
            trial.write_bytes((root / "docs/solutions/FirstProof.lean").read_bytes() + "-- 내 풀이\n".encode())
            checked = subprocess.run(
                [sys.executable, str(root / "tools/grade.py"), "FirstProof", str(trial)],
                env=dict(os.environ, LC_ALL="C", PYTHONCOERCECLOCALE="0", PYTHONUTF8="0"),
                capture_output=True, encoding="utf-8", timeout=45, check=True,
            )
            self.assertIn("통과 FirstProof", checked.stdout)

    def test_start_in_korean_checkout_with_redirected_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "한글 교재"
            shutil.copytree(browser_lab.ROOT / "tools", root / "tools")
            starter = root / "docs/start/FirstProof.lean"
            starter.parent.mkdir(parents=True)
            shutil.copy(browser_lab.ROOT / "docs/start/FirstProof.lean", starter)
            shutil.copy(browser_lab.ROOT / "lean-toolchain", root)
            for utf8 in ("0", "1"):
                with self.subTest(utf8_mode=utf8):
                    env = dict(os.environ, LC_ALL="C", PYTHONCOERCECLOCALE="0", PYTHONUTF8=utf8,
                               PYTHONIOENCODING="cp1252:strict")
                    with subprocess.Popen([sys.executable, "tools/browser_lab.py", "FirstProof", "--no-open"],
                                          cwd=root, env=env, stdout=subprocess.PIPE) as server:
                        try:
                            printed = server.stdout.readline().removesuffix(b"\n")
                            self.assertEqual(printed, os.fsencode(root / ".workbook/browser/TrialFirstProof.lean"))
                            url = server.stdout.readline().strip().decode("ascii")
                            with urlopen(url + "source", timeout=5) as response:
                                self.assertEqual(json.load(response)["source"].encode(), starter.read_bytes())
                        finally:
                            server.terminate()

    def test_prepare_and_grade_checker_in_korean_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "한글 교재"
            shutil.copytree(browser_lab.ROOT / "tools", root / "tools")
            shutil.copytree(browser_lab.ROOT / "docs", root / "docs")
            shutil.copy(browser_lab.ROOT / "lean-toolchain", root)
            checker = root / "내검사기.lean"
            checker.write_bytes((root / "docs/solutions/Checker.lean").read_bytes()
                                + b"\ndef checkStamp2026 : Nat := 731\n#check checkStamp2026\n")
            submission = root / "TrialSoundness.lean"
            submission.write_bytes((root / "docs/solutions/Soundness.lean").read_bytes()
                                   + b"\nexample : checkStamp2026 = 731 := rfl\n")
            env = dict(os.environ, LC_ALL="C", PYTHONCOERCECLOCALE="0", PYTHONUTF8="0")
            prepared = subprocess.run([sys.executable, "tools/prepare.py", "Soundness", "--checker", checker.name],
                                      cwd=root, env=env, capture_output=True, check=True)
            self.assertIn(os.fsencode(checker.name), prepared.stderr)
            self.assertIn(b"checkStamp2026 : Nat", prepared.stderr)
            module_path = prepared.stdout.removesuffix(b"\n")
            self.assertEqual(module_path, os.fsencode(root / ".workbook/Soundness"))
            subprocess.run(["lean", submission.name], cwd=root,
                           env=dict(env, LEAN_PATH=os.fsdecode(module_path)), check=True, capture_output=True)
            graded = subprocess.run([sys.executable, "tools/grade.py", "Soundness", submission.name,
                                     "--checker", checker.name], cwd=root, env=env, check=True, capture_output=True)
            self.assertIn(os.fsencode(checker.name), graded.stdout)
            self.assertIn("통과 Soundness".encode(), graded.stdout)

            with checker.open("ab") as f:
                f.write(b"#check missingReaderDeclaration\n")
            failed = subprocess.run([sys.executable, "tools/prepare.py", "Soundness", "--checker", checker.name],
                                    cwd=root, env=env, capture_output=True)
            self.assertEqual(failed.returncode, 1)
            self.assertEqual(failed.stdout, b"")
            self.assertIn(b"missingReaderDeclaration", failed.stderr)
            self.assertIn(b"error", failed.stderr)

    def test_queued_grade_keeps_last_accepted_revision(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            starter = root / "docs/start/FirstProof.lean"
            starter.parent.mkdir(parents=True)
            starter.write_bytes("-- 시작\n".encode())
            (root / "lean-toolchain").write_bytes((browser_lab.ROOT / "lean-toolchain").read_bytes())
            (root / "tools").mkdir()
            (root / "tools/browser").symlink_to(browser_lab.ROOT / "tools/browser", target_is_directory=True)
            (root / "tools/grade.py").write_text(
                "from pathlib import Path\nimport time\nPath('grading').touch()\ntime.sleep(60)\n")
            env = dict(os.environ, LC_ALL="C", PYTHONCOERCECLOCALE="0", PYTHONUTF8="0")
            with subprocess.Popen([sys.executable, __file__, str(root)], stdout=subprocess.PIPE,
                                  env=env, text=True) as server:
                try:
                    trial = Path(server.stdout.readline().strip())
                    url = server.stdout.readline().strip()
                    with urlopen(url, timeout=5) as page:
                        self.assertIn("실습", page.read().decode())
                    self.assertEqual(starter.read_bytes(), trial.read_bytes())
                    with urlopen(url + "source", timeout=5) as source:
                        initial = json.load(source)["revision"]
                    accepted = "-- 먼저 저장한 증명\n"
                    revision = hashlib.sha256(accepted.encode()).hexdigest()
                    with ThreadPoolExecutor(2) as clients:
                        first = clients.submit(post, url, accepted, initial)
                        wait_for(root / "grading")
                        with urlopen(url + "source", timeout=5) as source:
                            self.assertEqual(json.load(source)["revision"], revision)
                        second = clients.submit(post, url, "-- 대기 중인 증명\n", revision)
                        wait_for(root / "queued")
                        server.send_signal(signal.SIGINT)
                        self.assertEqual(server.wait(timeout=5), 0)
                        self.assertEqual(first.result()[1]["revision"], revision)
                        self.assertEqual(second.result()[0], 503)
                    self.assertEqual(trial.read_bytes(), accepted.encode())
                    self.assertEqual(hashlib.sha256(trial.read_bytes()).hexdigest(), revision)
                finally:
                    if server.poll() is None:
                        server.terminate()


if __name__ == "__main__":
    serve_fixture(Path(sys.argv[1]))
