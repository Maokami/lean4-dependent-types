"""Merge a current, checked, human-approved translation-only pull request."""
import json
import os
import re
import subprocess
import sys


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def merge(number):
    if not re.fullmatch(r"[1-9][0-9]*", number):
        raise ValueError("invalid PR number")
    repo = os.environ["GITHUB_REPOSITORY"]
    info = json.loads(gh("pr", "view", number, "-R", repo, "--json",
                         "state,baseRefName,headRefOid,isCrossRepository,isDraft,changedFiles,"
                         "files,author,latestReviews,mergeStateStatus"))
    sha = info["headRefOid"]
    if (info["state"] != "OPEN" or info["baseRefName"] != "main" or info["isDraft"]
            or info["isCrossRepository"] or info["mergeStateStatus"] != "CLEAN"):
        raise ValueError("열린 동일 저장소 main 대상 clean PR 필요")
    files = info["files"]
    if not files or len(files) != info["changedFiles"] or not all(
            re.fullmatch(r"translations/[a-z]+\.json", f["path"]) for f in files):
        raise ValueError("번역 전용 변경 필요")
    reviews = json.loads(gh("api", "--paginate", "--slurp", f"repos/{repo}/pulls/{number}/reviews"))
    current = {r["author"]["login"] for r in info["latestReviews"] if r["state"] == "APPROVED"}
    if any(r["state"] == "CHANGES_REQUESTED" for r in info["latestReviews"]):
        raise ValueError("수정 요청이 남음")
    if not any(r["state"] == "APPROVED" and r["commit_id"] == sha
               and r["user"]["type"] == "User" and r["user"]["login"] in current
               and r["user"]["login"] != info["author"]["login"]
               and r["author_association"] in {"OWNER", "MEMBER", "COLLABORATOR"}
               for page in reviews for r in page):
        raise ValueError("현재 head에서 작성자 외 사람의 승인 필요")
    runs = json.loads(gh("api", f"repos/{repo}/actions/workflows/check.yml/runs?event=pull_request&head_sha={sha}"))
    if not any(r["conclusion"] == "success" and any(p["number"] == int(number)
               for p in r["pull_requests"]) for r in runs["workflow_runs"]):
        raise ValueError("현재 PR head의 workbook 검사 성공 필요")
    print(gh("api", "-X", "PUT", f"repos/{repo}/pulls/{number}/merge", "-f", f"sha={sha}",
             "-f", "merge_method=merge"))


if __name__ == "__main__":
    merge(sys.argv[1])
