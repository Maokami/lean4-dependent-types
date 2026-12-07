# 자동 검토가 멈췄을 때

정정 Issue와 제안 PR은 GitHub에 그대로 남는다. 모델과 Actions를 모두 쓸 수 없는 동안에도 관리자는 같은 대기열을 읽을 수 있다. 저장소 루트에서 GitHub CLI에 로그인한 상태로 다음을 실행한다.

```sh
python3 scripts/reader_feedback.py --queue
```

각 항목의 `url`을 열어 원문을 읽는다. 사람이 이미 작업 중인 변경안은 [열린 검토 PR](https://github.com/Maokami/lean4-dependent-types/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)에서 확인한다. 원고 수정과 검토 기록은 [공통 PR 절차](feedback-maintenance.ko.md#사람이-직접-고치는-경우)를 따른다.

로컬의 `bash scripts/verify.sh`는 결제나 Actions dispatch 없이 CI와 같은 검사를 실행한다. 필요한 도구는 다음과 같다.

- 저장소에 고정한 Lean/Lake
- Python 3과 PyYAML
- Node.js
- GitHub CLI와 gh-aw v1.2.2

## 어디에서 멈췄는지 확인하기

| 관찰 | 관리자가 할 수 있는 일 |
|---|---|
| GitHub 작업이 대기 중이거나 job을 하나도 시작하지 못함 | 실행의 annotation, [GitHub Status](https://www.githubstatus.com/), 동시 실행 중인 작업을 확인한다. 이 저장소는 비공개다. 그래서 호스팅 러너 시간이 계정의 무료 분량에서 차감된다. 분량을 넘으면 예산 설정에 따라 실행이 멈출 수 있다. [Billing & licensing](https://github.com/settings/billing)에서 사용량과 예산을 확인한다. [과금 기준](https://docs.github.com/en/billing/concepts/product-billing/github-actions) · [Actions 제한](https://docs.github.com/en/actions/reference/limits) |
| Claude API에서 429 또는 일시적인 529 | 429는 응답의 `retry-after`를 따르고 요청 빈도를 낮춘다. 529는 서비스 과부하이므로 복구 뒤 다시 시도한다. PL 교재와 같은 키를 쓰면 두 저장소의 요청이 같은 한도를 나눠 쓴다. [API 제한](https://platform.claude.com/docs/en/api/rate-limits) · [오류 코드](https://platform.claude.com/docs/en/api/errors) |
| Claude API 잔액 또는 지출 한도 부족 | [Claude Console Billing](https://platform.claude.com/settings/billing)에서 잔액과 조직·워크스페이스 spend limit을 확인한다. 키 오류나 권한 오류면 자격 증명과 조직부터 확인한다. |
| 모델은 실행됐지만 글을 읽지 못했거나 PR이 생기지 않음 | gh-aw 실행의 `agent`, `detection`, `safe_outputs`, `conclusion`을 확인한다. `DIFC-FILTERED`, `report_incomplete`, `missing_terminal_safe_output`은 사용량 소진을 뜻하지 않는다. 원문 권한과 출력 경로를 확인하거나 수동 대기열에서 처리한다. |
| triage가 “대시보드 미설정”으로 끝남 | 저장소 변수 `MAINTENANCE_ISSUE`에 `[Maintenance] Issue·PR 정리 현황` Issue의 번호가 있는지 확인한다. [활성화 절차](continuous-ai.ko.md#활성화-전-소유자-작업) |

## 비용을 들이지 않고 대기하거나 다시 시작하기

AI 워크플로 다섯 개(`korean-translation`, `maintenance-triage`, `pr-revision`, `reader-correction`, `reader-feedback`)는 모델을 부르기 전에 `scripts/review_capacity.py`를 실행한다.

- API 키가 없거나 저장소 Actions 변수 `TEXTBOOK_AI_MODE`가 이 실행을 허용하지 않으면 모델 호출을 건너뛴다. `auto`(기본)는 사건·예약·사람의 실행이 모두 모델을 부른다. `manual`은 사람이 시작한 실행(Run workflow, 사람의 재실행, 소유자의 `/revise` 요청)만 모델을 부르고 사건과 예약은 기다린다. `off`(그 밖의 값)는 모든 모델 호출을 멈춘다. 대신 작업 요약에 수동 경로를 남긴다.
- 독자 검토에서는 보류된 글의 링크와 리비전 키를 모델 없이 표시한다.
- 기본값은 `auto`다. **Refresh repository status**의 보정기도 `TEXTBOOK_AI_MODE`와 API 키 유무(`HAS_KEY`)를 넘겨받는다.

실행 이력을 읽어, 같은 워크플로·같은 커밋에서 최근 24시간 안에 실패한 실행이 있으면 자동 사건은 기다린다. 러너 준비나 컨테이너 다운로드 단계만 실패한 경우는 이 보류에서 뺀다.

자동 실행 상한은 매일 00:00 UTC (09:00 KST)에 초기화된다. 사람이 시작한 **Run workflow**는 상한에 포함되지 않는다.

| 워크플로 | 하루 자동 상한 | 상한에 닿았을 때 |
|---|---|---|
| 한국어 번역 | 6회 | **Continuous Korean translation → Run workflow** 또는 번역 문서의 로컬 절차 |
| 독자 의견 | 6회 | **Continuous reader feedback → Run workflow** 또는 위 CLI로 대기열 직접 검토 |
| 현황 정리(triage) | 12회 | **Continuous issue and PR triage → Run workflow** |

gh-aw 자체의 하루 크레딧 관문은 저장소 변수 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`로 정한다. 권장값은 500이고, 비어 있으면 5000이다. 이 관문에 걸리면 gh-aw의 admission 단계가 실행을 멈춘다.

복구한 뒤에는 `TEXTBOOK_AI_MODE`를 `auto`로 되돌리고 필요한 워크플로 하나를 **Run workflow**로 실행한다. 사람이 요청한 실행은 실패 대기 시간을 건너뛴다. 그다음 아래 순서로 확인한다.

1. 원래 피드백에 대한 검토와 PR
2. 정확한 PR head의 검사
3. 병합 후 배포와 문단 링크

로컬 빌드는 미리보기를 줄 뿐이다. GitHub의 필수 검사나 게시 완료를 대신 기록하지 않는다.

## 미리보기를 로컬에서 만들기

artifact를 받지 못하면 검토할 소스에서 같은 빌드 명령으로 미리보기를 만든다. [elan](https://github.com/leanprover/elan#installation)으로 설치하면 `verso/lean-toolchain`에 고정된 버전을 쓴다. 아래의 `36`은 검토할 PR 번호로 바꾼다.

```sh
git fetch origin pull/36/head
git worktree add --detach ../textbook-preview FETCH_HEAD
cd ../textbook-preview
git rev-parse HEAD
python3 verso/build_site.py
python3 verso/check_study.py
python3 -m http.server 3000 --bind 127.0.0.1 --directory verso/site/html-multi
```

출력된 커밋이 검토할 PR의 head와 같은지 확인한 뒤 `http://127.0.0.1:3000/chapter-01/`을 연다. 이 방법은 GitHub CI 성공을 대신하지 않는다.

## 필수 검사 적용

PL 교재의 기본 브랜치에는 다음 classic branch protection이 걸려 있다.

- 필수 검사 **Textbook verification**(non-strict)
- 코드 소유자 승인
- 갱신 시 오래된 승인 무효화
- `enforce_admins=false`

이 저장소의 `main`은 아직 보호되지 않았다. 같은 규칙을 적용해야 `merge_translation.py`의 자동 병합 조건과 GitHub의 병합 조건이 같아진다. 비공개 저장소에서 쓰려면 GitHub Pro 이상이 필요하다. [GitHub 보호 브랜치](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches)

## 자동 보정 확인

**Refresh repository status**의 `reconcile` job은 Issue·PR 사건, 지정 워크플로의 완료, 매시 43분 예약에서 기본 브랜치 상태를 확인한다. 조건별로 다음 요청을 다시 보낸다.

| 조건 | 보정기가 하는 일 |
|---|---|
| 최근 성공 Pages 배포 뒤 게시 대상(`verso/`, `feedback/reviews/`, `pages.yml`)이 바뀌었고 HEAD가 10분 넘게 지남 | Pages 게시 요청 |
| 대기 장이 있고, 열린 번역 PR이 없거나 모두 자동 교체 조건을 만족함. 그리고 영어 장·한국어 원고·용어 파일의 지문이 마지막 번역 실행과 다르거나, 그 뒤 번역 PR 또는 차단 Issue가 닫힘 | 번역 요청 |
| 신뢰하는 봇 PR의 교재 검사 상태가 10분 넘게 비어 있음 | 후속 검사 요청 |
| Ready 상태 번역 봇 PR에 현재 head의 소유자 승인과 최신 검사 성공이 있음 | 빠진 병합 호출 요청 |
| 현재 HEAD에서 6시간 안에 시작한 자동 첫 시도가 인프라 준비 단계에서 실패함 | 한 번 재실행. `workflow_dispatch`는 `github-actions[bot]` 또는 `maokami-pl-textbook[bot]`이 요청한 경우만 |

반복 요청에는 상한이 있다.

- 같은 기준 커밋에서 봇 요청이 세 번 실패하거나 취소되면 해당 자동 요청을 멈춘다.
- 병합 호출은 10분 간격으로 최대 세 번이다.
- API 오류는 해당 대상의 요약에 남기고, 다른 대상의 복구는 계속한다.

이 보정을 깨우는 워크플로 완료 이벤트는 다음과 같다.

- **Publish textbook**
- **Reader feedback checks and decisions**
- **Feedback automation tests**
- **Continuous reader feedback**
- **Continuous Korean translation**
- **Continuous issue and PR triage**

**Continuous PR revision**과 **Reader correction review**의 완료는 보정을 깨우지 않는다.

저장소 변수 `RECONCILE_DRY_RUN`에 따라 동작이 달라진다.

- **비어 있을 때:** 사건과 예약으로 시작한 보정이 조건을 충족하면 실제로 재실행하거나 dispatch한다.
- **수동 실행:** **Refresh repository status → Run workflow**는 `dry_run=true`가 기본이어서 결정만 요약에 기록한다.
- **`true`일 때:** 모든 보정이 미리보기로 바뀐다.

사실 댓글 갱신은 별도 job이므로 미리보기 중에도 실행된다.

## GitHub App 토큰 발급 실패

PR이 생기지 않거나 번역 병합·triage 요청이 멈췄다면 해당 job의 토큰 발급 단계를 본다.

- **발급 단계가 생략됨:** variable이나 secret이 비어 기본 토큰을 쓴 것이다.
- **발급 단계가 실패함:** 다음 순서로 확인한다.
  1. repository variable의 Client ID
  2. repository secret의 PEM 본문과 줄바꿈
  3. App 설치 범위에 이 저장소가 포함됐는지
  4. 승인된 권한

필요한 권한은 [GitHub App 설정](feedback-maintenance.ko.md#github-app-설정)에 있다.
