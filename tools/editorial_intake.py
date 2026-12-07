"""Select a bounded, reproducible manuscript review without executing PR code."""
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from editorial_target import target

MODEL = "Qwen/Qwen2.5-1.5B-Instruct"
REVISION = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
ROOT = Path(__file__).resolve().parents[1]


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def paths(slug):
    unit = "FirstProof" if slug == "first" else "SystemF" if slug == "systemf" else slug.capitalize()
    return [f"docs/{slug}.md", f"docs/hints/{slug}.md", f"docs/solutions/{slug}.md",
            f"docs/start/{unit}.lean", f"docs/solutions/{unit}.lean"]


def snapshot(files):
    return hashlib.sha256(json.dumps(files, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def main():
    repo = os.environ["GITHUB_REPOSITORY"]
    sha = os.environ["GITHUB_SHA"]
    chapters = list(json.loads((ROOT / "tools/chapter_reviews.json").read_text()))
    requested = os.getenv("WORKBOOK_CHAPTER", "").lower()
    if requested == "auto":
        requested = ""
    if requested == "firstproof":
        requested = "first"
    if requested and requested not in chapters:
        raise ValueError("unknown chapter")
    number = os.getenv("REVIEW_PR")
    summary = None
    if number:
        if not re.fullmatch(r"[1-9][0-9]*", number):
            raise ValueError("invalid PR number")
        pr = json.loads(gh("pr", "view", number, "--repo", repo, "--json",
                           "headRefOid,isCrossRepository,state,files,comments,commits"))
        if pr["isCrossRepository"] or pr["state"] != "OPEN":
            raise ValueError("열린 동일 저장소 PR을 선택하세요")
        sha = pr["headRefOid"]
        changed = {f["path"] for f in pr["files"]}
        chapters = [slug for slug in chapters if changed.intersection(paths(slug))]
        for comment in pr["comments"]:
            if comment["author"]["login"].removesuffix("[bot]") != "chatgpt-codex-connector":
                continue
            match = re.search(r"<!-- codex-review-state:v1 (.+?) -->", comment["body"])
            if match:
                state = json.loads(match[1])["code_review"]
                if state["commit_sha"] == sha:
                    summary = state
    if not requested and chapters:
        week = datetime.now(timezone.utc).date().toordinal() // 7
        start = week % len(chapters)
        chapters = chapters[start:] + chapters[:start]
    if requested:
        if requested not in chapters:
            raise ValueError("선택한 장의 원고 변경이 없습니다")
        chapters = [requested]

    def contents(path):
        if sha == os.environ["GITHUB_SHA"]:
            return (ROOT / path).read_text()
        payload = json.loads(gh("api", f"repos/{repo}/contents/{path}?ref={sha}"))
        return base64.b64decode(payload["content"]).decode()

    previous = set(gh("api", "--paginate", f"repos/{repo}/actions/artifacts?per_page=100",
                      "--jq", ".artifacts[].name").splitlines())
    decisions = json.loads((ROOT / "tools/editorial_decisions.json").read_text())
    if number:
        names = json.loads(gh("api", f"repos/{repo}/contents/tools?ref={sha}"))
        if any(f["name"] == "editorial_decisions.json" for f in names):
            decisions.update(json.loads(contents("tools/editorial_decisions.json")))
    ledger = gh("api", "--paginate", f"repos/{repo}/issues/45/comments?per_page=100",
                "--jq", '.[] | select(.user.login == "github-actions[bot]") | .body')
    # The revision identifies the evidence and validation protocol. An updated protocol
    # can be evaluated manually on the same text while human decisions stay binding.
    protocol = "v3"
    today = datetime.now(timezone.utc).date().isoformat()
    daily = int(gh("api", f"repos/{repo}/actions/workflows/pilot.yml/runs?created={today}&per_page=1",
                   "--jq", ".total_count"))
    report = {"sha": sha, "event": os.environ["GITHUB_EVENT_NAME"], "pr": number,
              "code_review": summary, "status": "대상 없음", "model": MODEL, "revision": REVISION}
    report.update(protocol=protocol, workflow_sha=os.environ["GITHUB_SHA"])
    if daily > 2 or os.environ["GITHUB_RUN_ATTEMPT"] != "1":
        report["status"] = "UTC 일일 실행 상한 또는 동일 실행 재시도"
    else:
        for slug in chapters:
            files = {p: contents(p) for p in paths(slug)}
            key = snapshot(files)
            if f"textbook-pilot-{protocol}-{key}" in previous or f"editorial-run {protocol} {key}" in ledger or key in decisions:
                continue
            selected = None
            if number:
                # Inspect newest manuscript edits first, pinned to PR commits already read.
                # A merge or an unrelated tool change can be skipped without running its code.
                for commit in reversed(pr["commits"]):
                    detail = json.loads(gh("api", f"repos/{repo}/commits/{commit['oid']}"))
                    changes = {f["filename"]: {line[1:] for line in f.get("patch", "").splitlines()
                                              if line.startswith("+") and not line.startswith("+++")}
                               for f in detail["files"] if f["filename"] in files}
                    if changes:
                        selected = target(files, changes)
                        if selected:
                            break
            else:
                selected = target(files)
            if not selected:
                report["status"] = "문단·선언 대응 수동 검토 필요"
                report.setdefault("unmatched_chapters", []).append(slug)
                continue
            report.update(status="ready", chapter=slug, fingerprint=key, sources=files, selected=selected)
            break
    Path("report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2))
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("ready=" + str(report["status"] == "ready").lower(), file=out)
        print("key=" + protocol + "-" + report.get("fingerprint", os.environ["GITHUB_RUN_ID"]), file=out)


if __name__ == "__main__":
    main()
