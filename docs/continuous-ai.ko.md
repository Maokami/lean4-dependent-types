# Continuous AI와 저장소 운영 자동화

이 문서는 `Maokami/lean4-dependent-types`의 `.github/workflows/`에 있는 AI 워크플로와 그 주변의 일반 워크플로를 한곳에 정리한다. 구조와 안전장치는 참조 교재 `Maokami/programming-languages`(이하 PL)의 `curriculum-v1.2` `2ae8cd2` 판을 그대로 따른다. 경로와 상수만 이 교재에 맞췄다. 바꾼 부분은 표마다 **PL 대비 차이와 이유** 행에 적었다.

이 워크플로들은 기본 브랜치 `main`에 병합된 뒤에야 동작한다. 아래 [활성화 전 소유자 작업](#활성화-전-소유자-작업)을 마치기 전에는 AI 워크플로가 모델을 부르지 않는다. 실행되더라도 키 없음 또는 대시보드 미설정을 작업 요약에 남기고 끝난다.

## 공통 원칙

- **AI 워크플로 다섯 개**(gh-aw v1.2.2로 컴파일)는 모두 Claude 엔진을 쓰고 `strict` 모드로 컴파일한다. 모델 출력은 별도 `detection` job이 Claude Haiku로 위협 검사를 한다. 저장소에 쓰는 일은 `safe_outputs` job만 한다. 이 job은 종류·개수·경로·패치 크기 상한을 검사한 뒤에만 쓴다. AI의 GitHub 도구는 읽기 전용이다.
- 모델을 부르기 전에 `scripts/review_capacity.py`가 다음 조건을 차례로 확인한다. 하나라도 걸리면 모델을 부르지 않고 작업 요약에 수동 경로를 남긴다.
  1. `TEXTBOOK_AI_MODE`가 이 실행을 허용하지 않는다. `auto`(기본)는 사건·예약·사람의 실행이 모두 모델을 부른다. `manual`은 사람이 시작한 실행(Run workflow, 사람의 재실행, 소유자의 `/revise` 요청)만 모델을 부르고 사건과 예약은 기다린다. `off`(그 밖의 값)는 모든 모델 호출을 멈춘다.
  2. `ANTHROPIC_API_KEY`가 없다.
  3. 같은 커밋에서 24시간 안에 실패한 실행이 있다.
  4. **UTC 하루 자동 실행 상한**에 닿았다(번역 6, 독자 의견 6, triage 12).
- 사람이 Actions에서 **Run workflow**로 직접 시작한 실행과 사람이 누른 재실행은 상한과 실패 보류를 건너뛴다.
- 실행마다 상한이 두 겹으로 걸린다. 하나는 `--max-budget-usd`, 턴 수, 시간 제한이다. 다른 하나는 gh-aw의 `max-ai-credits`(1 AIC = USD 0.01)다. 저장소 변수 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`를 정하면 gh-aw가 워크플로마다 하루 크레딧 관문을 추가로 적용한다. 변수가 없으면 gh-aw 기본값 5000을 쓴다. PL은 500으로 설정했다.
- PR을 만들거나 병합하거나 triage를 요청하는 네 곳은 전용 GitHub App 토큰을 쓴다. App이 만든 사건은 다음 워크플로를 깨운다. App 설정이 없으면 기본 `GITHUB_TOKEN`으로 동작한다. 이때 GitHub의 재귀 방지 규칙 때문에 후속 실행이 자동으로 이어지지 않으므로, 보정기(`automation_reconcile.py`)가 빠진 전이를 다시 요청한다.
- 독자 글, PR 본문, 댓글, 가져온 문서는 모두 데이터로만 다룬다. PR head의 코드는 권한 없는 빌드 job에서만 실행한다. 알림과 상태 쓰기는 기본 브랜치 코드가 한다.

## AI 워크플로

시각은 cron 기준이다. GitHub의 예약 실행은 지연되거나 누락될 수 있다. KST = UTC+9.

| 항목 | Continuous reader feedback | Continuous Korean translation | Continuous PR revision | Continuous issue and PR triage | Reader correction review |
|---|---|---|---|---|---|
| 원본 / lock | `reader-feedback.md` / `.lock.yml` | `korean-translation.md` / `.lock.yml` | `pr-revision.md` / `.lock.yml` | `maintenance-triage.md` / `.lock.yml` | `reader-correction.md` / `.lock.yml` |
| 트리거 | `textbook feedback` Issue의 opened·edited(제목·본문)·reopened·labeled, 사람 댓글의 created·edited·deleted, 예약, 수동(`smoke_test` 입력) | `main` push 중 `verso/DTBook/Ch*.lean`·`Translations/**`·`Glossary.lean`·`verso/term-evidence.json` 변경, 예약, 수동. 활성화 허용 봇 `github-actions[bot]`, `maokami-pl-textbook[bot]` | 저장소 소유자의 PR 댓글 `/revise …` 또는 현재 head에 대한 **Request changes** 리뷰 (`roles: [admin]`) | 사람의 Issue 사건·댓글, `Reader feedback checks and decisions`·`Publish textbook` 성공, 예약, 수동, `maintenance-dispatch.yml`의 dispatch | 수동만(`issue` 번호 입력) |
| 예약 | 00:37 UTC (09:37 KST) 매일 | 03:19 UTC (12:19 KST) 매일 | 없음 | 01:17 UTC (10:17 KST) 매일 | 없음 |
| 엔진·모델 | Claude Sonnet, 검사 Haiku | Claude Sonnet, 검사 Haiku | Claude Sonnet, 검사 Haiku | Claude Sonnet, 검사 Haiku | Claude Haiku (출력은 `staged`) |
| 실행 상한 | USD 2 · 35턴 · 20분 · 100 AIC | USD 2 · 45턴 · 30분 · 100 AIC | USD 2 · 40턴 · 25분 · 100 AIC | USD 1 · 24턴 · 12분 · 60 AIC | USD 0.5 · 8턴 · 8분 · 20 AIC |
| UTC 하루 자동 상한 | 6회 | 6회 | 없음(소유자의 명시적 요청만 받음) | 12회 | 없음(수동만) |
| agent 권한 | contents·issues·discussions·pull-requests 읽기 | contents 읽기 | contents·pull-requests·issues·discussions 읽기 | actions·contents·issues·pull-requests·checks 읽기 | contents·issues 읽기 |
| 도구 | edit, bash, GitHub 읽기(repos·issues·discussions·pull_requests) | edit, bash, web-fetch(허용 도메인: `terms.tta.or.kr`, `lean-lang.org`, `prl.korea.ac.kr`, `kwangkeunyi.snu.ac.kr`) | edit, bash, GitHub 읽기 | GitHub 읽기만(bash·edit 없음) | GitHub 읽기만 |
| safe-outputs | `create-pull-request` 최대 1, 제목 `[Reader feedback] `, 라벨 `reader proposal`, 리뷰어 `Maokami`, base `main`, 파일 `verso/DTBook/Ch*.lean`·`Glossary.lean`·`Translations/Ch*.lean`·`feedback/reviews/*.json`, 8파일·256KB, 대체 Issue 끔 | `create-pull-request` 최대 1, draft, 제목 `[Korean translation] `, 파일 `Translations/Ch*.lean`·`Glossary.lean`·`term-evidence.json`, 3파일·128KB | `push-to-pull-request-branch` 최대 1(요청한 PR만, 위 독자 의견 파일 + `term-evidence.json`, 8파일·256KB), `add-comment` 최대 1 | `update-issue` 최대 1, 대상은 변수 `MAINTENANCE_ISSUE`의 Issue, 제목 접두어 `[Maintenance] `, 본문 교체만, Issue 생성 끔 | `add-comment` 최대 1(`staged`: 실제로 게시하지 않고 미리보기만 남김) |
| 입력 선택·중복 억제 | `scripts/reader_feedback.py`가 Issue 제목·본문·사람 댓글의 SHA-256 리비전 키를 만든다. 병합된 `feedback/reviews/<key>.json`과 신뢰된 봇 PR의 `reader-feedback` 표식에 이미 있는 키는 건너뛴다. 검토 대기 중인 AI 제안 PR이 있으면 기다린다. 사건 뒤 60초를 기다려 묶고, 한 번에 최대 3건을 처리한다. | `scripts/translation_intake.py`가 영어·용어 지문이 바뀐 장을 한 장 고른다. 소유자가 닫은 같은 지문의 번역 PR은 다시 만들지 않는다(`translation: retry` 라벨로 해제). 낡은 봇 초안은 24시간에 3건까지 교체한다. 사람 활동이 있는 초안은 보존한다. | `scripts/pr_revision.py`가 같은 저장소의 열린 봇 PR(`[Reader feedback]`+`reader proposal`, 또는 `[Korean translation]`)과 현재 head만 받는다. | `scripts/maintenance_intake.py`가 열린 항목·댓글·리뷰·현재 head 검사·최근 닫힌 PR 20개와 운영 문서 두 개를 해시한다. 대시보드 본문의 `#maintenance-snapshot-<hash>` 링크와 같으면 모델을 부르지 않는다. | 열린 `textbook feedback` Issue인지 확인한다. |
| 상태판·후속 | 원래 Issue에 봇 댓글 하나(제안→승인→게시 상태). `reader-feedback-followup.yml`이 검증과 `Closes` 관리 블록을 맡는다. | `reader-feedback-followup.yml`이 검증한다. 소유자가 현재 head를 승인하면 `translation-merge.yml`이 병합한다. | 요청 PR에 한국어 댓글 하나. 새 커밋은 다시 검증된다. | 대시보드 Issue 본문(AI 권고). 같은 Issue의 사실 댓글은 `maintenance-status.yml`이 AI 없이 갱신한다. `maintenance-publication.yml`이 게시를 확인한다. | 작업 요약의 staged 미리보기 |
| 필요한 secret·var | `ANTHROPIC_API_KEY`, (선택) `TEXTBOOK_APP_CLIENT_ID`+`TEXTBOOK_APP_PRIVATE_KEY`, `TEXTBOOK_AI_MODE` | 같음 | `ANTHROPIC_API_KEY`, `TEXTBOOK_AI_MODE` | `ANTHROPIC_API_KEY`, `MAINTENANCE_ISSUE`, `TEXTBOOK_AI_MODE` | `ANTHROPIC_API_KEY`, `TEXTBOOK_AI_MODE` |
| 수동 실행 | Actions → **Continuous reader feedback** → Run workflow. `smoke_test=true`면 검사용 JSON 하나만 담은 `[Smoke test]` PR을 만든다. 병합하지 말고 닫는다. | Actions → **Continuous Korean translation** → Run workflow | 실행 버튼 없음. PR 댓글 `/revise 요청 내용` | Actions → **Continuous issue and PR triage** → Run workflow | Actions → **Reader correction review** → Run workflow → `issue` 번호 |
| PL 대비 차이와 이유 | 경로 `PLBook`→`DTBook`. PL 고유의 언어 카드 3개를 허용 파일에서 뺐다(이 교재에 없다). Discussion #1의 승인 원고 접수 경로를 뺐다(PL 1장 일회성 자료). 프롬프트는 한 시간 세미나 대신 자습용 Lean 워크북을 기준으로 바꿨다. 다음 검사 항목을 명시했다: 객체언어와 메타언어 구분, 문맥·바인더·전제, 유도 단계의 규칙 근거, 산문 주장과 Lean 진술의 일치, 영한 대응. 힌트(`:::disclosure`)와 답(Solutions and Further Reading)의 위치도 명시했다. | 허용 도메인의 `docs.python.org`를 `lean-lang.org`로 바꿨다. 이 교재의 용어 근거는 Python 문서가 아니라 Lean 참조와 PL 강의 자료다. 이전 판 `Ko/` 디렉터리 언급을 뺐다. 코드 블록 불변, 객체언어·메타언어, 바인더·우주 수준 대조를 추가했다. | 허용 파일에서 언어 카드를 뺐다. 같은 도메인 검사 문단을 추가했다. | PL은 대시보드 번호(#27)를 원본에 고정한다. 이 저장소에는 아직 그 Issue가 없다. 그래서 저장소 변수 `MAINTENANCE_ISSUE`로 받고, intake·사실 댓글·게시 확인이 같은 변수를 쓴다. gh-aw 진단 기록(PL #6)은 번호 대신 `[aw] ` 제목과 Actions 작성자로 알아본다. 장별 `학습 기록 · N` Issue를 정리 대상에서 제외하라고 지시했다. | 세미나 발표자용 문구를 관리자용으로 바꿨다. 객체언어·메타언어, 바인더·전제, 산문·Lean 진술을 짚도록 했다. 읽을 경로에 `Translations`를 추가했다. |

### 가져오지 않은 AI 워크플로

| PL 워크플로 | 판단 | 이유 |
|---|---|---|
| `seminar-brief.md` (Seminar reading brief, 목요일 00:13 UTC, `seminar agenda` Issue) | 안 가져옴 | PL은 매주 한 시간 세미나의 발표자를 위해 Q&A Discussion과 정정 Issue를 요약한다. 이 교재는 자습용 워크북이다. 정해진 발표 회차와 발표자가 없다. Discussions는 공개 전환 뒤 독자 질문에 쓰지만, 발표 회차가 없으므로 주간 요약을 받을 사람이 없다. 정정 Issue는 Continuous reader feedback(PR)과 Reader correction review(요청 시 설명 미리보기)가 이미 다룬다. 같은 Issue를 매주 Haiku로 다시 요약하면 읽을 사람 없는 Issue에 비용만 든다. 세미나를 운영하기로 정하면 PL의 `seminar-brief.md`를 그대로 가져오면 된다. 그때 `review_capacity.py`의 선택지, `maintenance-status.yml`·`maintenance-publication.yml`의 workflow 목록, `automation_reconcile.py`의 `PRODUCERS`에 다시 넣고 `seminar agenda` 라벨을 만든다. |
| `publish-chapter01-feedback.yml` + `scripts/approved_feedback.py`, `publish_approved_feedback.py` | 안 가져옴 | PL Discussion #1(노드 ID 고정)에 PL 1장 검토 원고를 한 번 게시하는 전용 작업이다. 이 교재에는 해당 Discussion도 원고도 없다. |

## 일반 워크플로

| 워크플로(파일) | 트리거 | 권한 | 하는 일 | secret·var | PL 대비 차이와 이유 |
|---|---|---|---|---|---|
| Feedback automation tests (`feedback-tests.yml`, job 이름 **Textbook verification**) | `main` 대상 PR, `main` push 중 `scripts/**`·`tests/**`·`.github/**` | contents 읽기 | 변경 범위를 보고 `scripts/verify.sh --automation-only`(단위 테스트·번역 검사·JS 문법·lock 비교) 또는 전체 검사(Lean 빌드·`build_site.py`·`check_study.py`·브라우저 검사)를 한다. PR이면 미리보기 artifact도 올린다. | 없음 | 브랜치 이름만 바꿨다. `reader-intake` 경로는 사이트 접수 Worker를 들일 때를 위해 범위에 남겼다. |
| PR activity (`pr-activity.yml`) | `main` 대상 PR opened·edited·reopened·closed·synchronize·labeled·ready_for_review·converted_to_draft | 없음(`permissions: {}`) | 한 줄 `echo`만 실행하는 깨우기 신호다. checkout·비밀값·artifact가 없다. 아래 세 워크플로가 이 실행의 완료를 `workflow_run`으로 받는다. | 없음 | `pull_request_target`을 대신한다(템플릿 v0.4.0). 아래 「PR 사건의 후속」 참조. |
| Reader feedback checks and decisions (`reader-feedback-followup.yml`) | AI 3종·Publish textbook·PR activity 완료, 수동(`published_sha`, `retry_failed`, `pull_request`) | plan: deployments·actions·contents 읽기, pull-requests·issues·discussions·statuses 쓰기 | 봇 PR head를 권한 없는 job에서 빌드하고 `Textbook verification` 상태를 기록한다. 원래 Issue에 결정·게시 상태를 알린다. `change` 기록의 Issue를 `Closes` 관리 블록으로 연결한다. 게시 뒤 `close after publication` Issue를 닫는다. 결정 뒤 독자 의견 대기열을 다시 깨운다. | 없음 | 브랜치·경로·장 번호 범위(01–21)만 바꿨다. |
| Merge reviewed Korean translation (`translation-merge.yml`) | 번역 리뷰·후속 검사·테스트·PR activity 완료, 수동 | contents 쓰기, pull-requests·statuses 읽기 | 소유자가 현재 head를 승인했고, Actions 봇이 기록한 검사가 성공했고, 지문이 현재와 같은 한 장짜리 번역 PR만 squash 병합한다. App 토큰이 아니면 Pages·번역·triage를 이어서 요청한다. | `TEXTBOOK_APP_CLIENT_ID`, `TEXTBOOK_APP_PRIVATE_KEY`(선택) | 브랜치만 바꿨다. App slug 검사는 `maokami-pl-textbook`을 유지한다(같은 App을 이 저장소에도 설치). |
| Korean translation review submitted (`translation-review.yml`) | `pull_request_review` submitted | 없음 | 소유자의 번역 PR 승인을 `workflow_run` 사건으로 바꾼다. | 없음 | 브랜치만 바꿨다. |
| Queue maintenance after PR changes (`maintenance-dispatch.yml`) | PR activity 완료 중 PR이 열리거나 닫히거나 다시 열리거나 draft 상태가 바뀐 경우(사람 사건만) | actions 쓰기 | checkout·AI 키 없이 triage를 dispatch한다. | App 설정(선택) | 브랜치만 바꿨다. |
| Verify maintenance dashboard publication (`maintenance-publication.yml`) | AI 워크플로 완료 | actions·issues 읽기 | triage의 agent가 실행됐으면 대시보드 본문에 해당 실행의 감사 링크가 있는지 확인한다. 실패하면 복구 안내를 요약에 남긴다. | `MAINTENANCE_ISSUE` | PL의 고정 #27 대신 변수를 쓴다. 감시 목록에서 Seminar reading brief를 뺐다. |
| Refresh repository status (`maintenance-status.yml`) | Issue·댓글·Discussion 사건, PR activity와 지정 워크플로 완료, 매시 43분, 수동(`dry_run` 기본 true) | refresh: issues 쓰기 외 읽기 / reconcile: actions 쓰기 외 읽기 | refresh: 대시보드의 `자동 현황 · AI 없이 갱신` 댓글 하나를 갱신한다. reconcile: Pages 게시, 번역 요청, 누락된 검증, 승인된 번역 병합, 닫힌 독자 제안의 후속, 인프라 실패 재실행을 상한 안에서 다시 요청한다. | `MAINTENANCE_ISSUE`, `TEXTBOOK_AI_MODE`, `RECONCILE_DRY_RUN`, `ANTHROPIC_API_KEY` 유무 | 대시보드 번호를 변수로 받는다. 비공개 저장소의 Actions 사용 시간을 아끼려고 `MAINTENANCE_ISSUE`가 비어 있으면 두 job을 모두 건너뛴다(수동 실행의 reconcile만 동작). 매시 cron은 월 약 720회 실행되므로 대시보드를 만든 뒤에만 켠다. 감시 목록에서 seminar를 뺐다. |
| Template drift (`template-drift.yml`) | `main` 대상 PR·push | contents 읽기 | `.github/check_template_drift.py --strict`를 실행한다. | 없음 | PL #110을 그대로 가져왔다. |

`pages.yml`(Publish textbook)은 이 문서의 범위 밖이다. 책 검증은 PL처럼 `feedback-tests.yml`의 **Textbook verification** 한 job이 `scripts/verify.sh`와 브라우저 스모크로 맡는다(PR마다 Verso 전체 빌드를 한 번만 한다). 다만 위 워크플로는 다음을 전제로 한다.

- 워크플로 이름이 **Publish textbook**이다.
- `concurrency.group`이 `pages-publish-${{ github.ref }}`다.
- 성공한 배포의 `release.json`에 `source_commit`이 있다.
- `chain` job이 `reader-feedback-followup.yml`을 `published_sha`와 함께 dispatch한다.

`tests/test_workflow_recovery.py`의 `test_publication_chains_reader_followup`이 이 계약을 검사한다.

### PR 사건의 후속

이 저장소의 워크플로는 `pull_request_target`을 쓰지 않는다. 공개 저장소에서 이 트리거가 기본 정책으로 막혀 네 워크플로가 `startup_failure`로 끝났고, 소유자는 정책을 허용하지 않고 트리거를 바꾸기로 했다. 설계와 손실 목록은 템플릿 v0.4.0·v0.4.1의 `docs/pull-request-target.ko.md`에 있다. `template-drift.yml`의 `--strict` 검사가 `.github/workflows/`의 최상위 `on`에 이 트리거가 다시 들어오면 실패한다.

- **깨우기**: `pull_request` 워크플로 PR activity는 신호만 남긴다. 포크도 자기 PR에서 이 파일을 바꿀 수 있으므로, 권한이 있는 워크플로는 이 실행이 만든 데이터를 읽지 않는다.
- **출처 확인**: followup·translation-merge·maintenance-dispatch의 첫 job `pr_event`가 기준 브랜치의 `scripts/pr_event.py`를 읽기 권한으로 실행한다. 실행을 API로 다시 읽고, 실행·head 커밋·head 브랜치로 찾은 PR 후보 중 base·head 저장소·head 브랜치·SHA가 모두 맞는 PR이 정확히 하나일 때만 `valid=true`와 번호를 낸다. `same_repo`와 `state_change`도 API 기록으로 정한다. `state_change`는 열기·닫기·재개·draft 사건마다 그 head의 PR activity 실행 하나에만 참이다. 사건 뒤 첫 실행이 그 사건을 처리하지 못하면(실패했거나, 끝나기 전에 다른 head 커밋의 push가 들어왔거나, 미완료 앞 실행 때문에 보류하고 끝난 경우) 다음 적격 실행에 한 번만 넘긴다. 그래서 라벨·동기화 실행은 triage를 깨우지 않고, 열자마자 push해도 열기 triage는 한 번 돈다. 실행 생성이 사건보다 3분 넘게 늦으면 일일 triage가 처리한다.
- **판단**: `feedback_actions.py`는 `PR_NUMBER`로 받은 PR 하나를 현재 상태로 판단한다. 닫힌 같은 저장소 봇 제안은 그 `closed_at`에 대한 커밋 상태 영수증(`Reader feedback queue`)이 없고, 닫힌 뒤 시작한 `reader-feedback.lock.yml`의 `workflow_dispatch`·`schedule` 실행이 없을 때만 대기열을 깨운다(PR 댓글 실행은 세지 않는다). 실패한 검증은 가장 최근 재개가 실패 상태보다 나중일 때만 다시 시도한다.
- **번역 병합**: PR activity에서 온 신호는 `valid`·`same_repo`·`state_change`가 모두 참이어야 `merge`에 들어간다. 포크에서 시작한 followup과 닫힌 PR 복구 followup은 병합을 깨우지 않는다. 공개 사건(누구나 여는 Issue·댓글, 소유자가 아닌 사람의 `/revise` 요청)에서 시작한 producer의 followup은 제목이 `Reader feedback notices (public event)`라 병합 조건을 통과하지 못하고, 알림만 보내며 열린 봇 PR 검증도 시작하지 않는다. push·schedule·dispatch(쓰기 권한)와 소유자가 시작한 실행만 기본 제목을 받는다. 공개 사건 뒤 빠진 검증은 매시 reconcile이 복구한다. 열린 봇 PR 검증 복구 followup의 `wake_merge`는 `status`가 성공을 기록했을 때(`verified=true`)만 병합을 깨운다. 실패를 기록하고 정상 종료한 실행은 깨우지 않는다.
- **보정기의 병합 요청**: Refresh repository status는 Issue 댓글, Discussion, 포크의 PR activity처럼 누구나 만들 수 있는 사건으로도 깨어난다. 같은 저장소의 `workflow_run`도 공개 사건에서 시작했을 수 있다(공개 댓글이나 포크 PR 상태 변경이 깨운 triage, Issue가 깨운 Continuous reader feedback과 그 followup). 실행의 저장소만으로는 연쇄의 출발점을 알 수 없으므로, reconcile은 매시 schedule과 수동 실행에서만 번역 병합과 열린 봇 PR 검증 복구(완료하면 병합을 깨운다)를 요청한다(`merge_wakeup`). 번역 병합의 빠른 경로는 translation-merge.yml 자체의 트리거가 맡는다. 대시보드 갱신과 닫힌 PR 복구는 모든 사건에서 그대로 돈다.
- **복구**: 매시 reconcile이 7일 안에 닫힌 신뢰 제안(같은 저장소와 포크)마다, 닫힌 지 10분이 지났고 그 뒤 성공한 `Recover PR #N follow-up` 실행이 없으면 followup을 `pull_request=N`으로 한 번 dispatch한다. 실패가 3번 쌓이면 멈춘다. 복구 dispatch는 `pr_head`(head 저장소:브랜치)를 함께 보내 같은 PR의 PR activity followup과 같은 concurrency group에서 차례로 돈다. 뒤에 도는 실행은 앞 실행이 남긴 알림 표지와 대기열 영수증을 보고 다시 하지 않는다. 대기열 재개는 PR 단위로 직렬화한 `resume_queue` job(`reader-feedback-resume-queue-pr-<번호>`)이 `feedback_actions.py --resume-queue`로 맡는다. dispatch 직전에 PR을 다시 읽어 판단하고, POST 직전에 PR head 커밋 상태에 `pending` 진행 마커(`Resuming after <closed_at>`)를 남긴 뒤, 수락되면 `success` 영수증(`Resumed after <closed_at>`)으로 바꾼다. 명확한 HTTP 4xx 거절일 때만 `error`로 정리해 다시 시도할 수 있게 하고, 응답 유실이나 영수증 쓰기 실패에서는 `pending`을 남겨 중복 POST를 막는다. 실행 목록이 늦게 보여도 재개는 한 번이다(#75). 같은 group에서 대기 중인 실행은 새 실행이 오면 취소되며, 취소된 복구는 실패 receipt로 세어 다음 시각에 다시 시도한다.
- **triage 대기열 보호**: Continuous issue and PR triage의 concurrency group은 적격 사건만 `maintenance-triage`를 쓴다. `PR activity (` followup의 `workflow_run`, 실패한 실행, 다른 저장소 head 실행, 봇의 `issue_comment`·`issues`는 실행마다 따로 격리된 group(`maintenance-triage-ignored-<run_id>`)에서 바로 끝난다. 그래서 상태 변경 뒤 App이 보낸 triage `workflow_dispatch`가 followup 완료에 밀려 취소되지 않는다.
- **손실**: 처음 기여하는 포크 PR은 관리자가 실행을 승인하기 전에는 신호가 없고, 충돌이 있는 PR에서는 `pull_request`가 돌지 않는다. 대시보드는 매시 schedule이, 닫기는 위 복구가, 열린 봇 PR 검증은 기존 reconcile이 맡는다. 열린 PR의 reopen 신호를 놓치면, 이전 검증이 실패한 PR은 매시 보정으로 다시 검증되지 않는다(보정기는 실패 상태를 재시도하지 않는다). 소유자가 Reader feedback checks and decisions를 `retry_failed=true`로 수동 실행하면 다시 검증한다. `PR activity`는 필수 검사로 지정하지 않는다.

## 활성화 전 소유자 작업

아래 작업은 저장소 설정이라 이 PR이 하지 않는다. 순서대로 진행한다. 2–3·5–8번은 `python3 scripts/setup_repository.py`가 묻고 한 번에 설정한다. 값을 어디서 얻는지와 설정 후 확인 방법은 [저장소 설정 안내](repository-setup.ko.md)에 있다.

1. **기본 브랜치에 병합한다.** 일반 워크플로와 AI 워크플로는 `main`에 있어야 사건을 받는다.
2. **Secrets** (Settings → Secrets and variables → Actions → Secrets)
   - `ANTHROPIC_API_KEY`: 필수. 없으면 AI 워크플로는 모델 호출 전에 멈춘다.
   - `TEXTBOOK_APP_PRIVATE_KEY`: PL과 공유하는 App `maokami-pl-textbook`의 PEM 키 전체(줄바꿈 포함). 권장.
   - `COPILOT_GITHUB_TOKEN`: 필요 없다. lock의 OAuth 토큰 점검 단계가 참조만 한다.
3. **Variables** (같은 화면 → Variables)
   - `TEXTBOOK_APP_CLIENT_ID`: App의 Client ID. 권장.
   - `MAINTENANCE_ISSUE`: 아래 5번에서 만든 대시보드 Issue 번호(숫자만). triage·사실 댓글·게시 확인에 필수.
   - `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`: 권장 `500`(PL과 같음). 없으면 gh-aw 기본 5000을 쓴다.
   - `TEXTBOOK_AI_MODE`: 선택. `auto`(기본)는 사건·예약·사람의 실행이 모두 모델을 부른다. `manual`은 사람이 시작한 실행(Run workflow, 사람의 재실행, 소유자의 `/revise` 요청)만 모델을 부르고 사건과 예약은 기다린다. `off`(그 밖의 값)는 모든 모델 호출을 멈춘다. 처음 켤 때는 `manual`로 두고 아래 10번의 수동 스모크로 확인한 뒤 `auto`로 바꿀 수 있다.
   - `RECONCILE_DRY_RUN`: 선택. `true`면 보정기가 요청하지 않고 결정만 기록한다.
4. **GitHub App 설치.** PL에서 쓰는 App `maokami-pl-textbook`(로그인 `maokami-pl-textbook[bot]`)의 설치 범위에 이 저장소를 추가한다(App 설정 → Install App → Only select repositories). 권한은 Contents·Pull requests·Actions 읽기·쓰기, Metadata 읽기다. 같은 App을 쓰므로 Client ID와 키는 PL과 같은 값이다. 새 App을 만들면 slug가 달라진다. 그때는 `scripts/reader_feedback.py`의 `AUTOMATION_LOGINS`, `korean-translation.md`의 `bots`, `pr-revision.md` 프롬프트, `translation-merge.yml`·`maintenance-dispatch.yml`의 slug 검사, `translation-review.yml`의 작성자 조건, `tests/test_workflow_recovery.py`의 `APP`, `docs/feedback-maintenance.ko.md`를 함께 고친다. 그다음 `gh aw compile`로 lock을 다시 만든다.
5. **대시보드 Issue 만들기.** 제목이 정확히 `[Maintenance] Issue·PR 정리 현황`인 Issue를 하나 연다. 본문은 비워도 된다. 그 번호를 `MAINTENANCE_ISSUE`에 넣는다. 제목이 다르면 intake가 대시보드 식별 불일치로 실패한다.
6. **라벨 만들기.**

   | 라벨 | 쓰는 곳 |
   |---|---|
   | `textbook feedback` | 정정 Issue. 독자 의견·Reader correction의 입력 |
   | `reader proposal` | AI·사람의 독자 제안 PR |
   | `close after publication` | 게시 확인 뒤 닫을 Issue |
   | `translation: retry` | 소유자가 닫은 번역 PR의 같은 지문을 다시 허용 |

   `agentic-workflows`는 gh-aw가 진단 Issue를 만들 때 스스로 붙인다.
7. **Actions 설정** (Settings → Actions → General)
   - **Workflow permissions → Allow GitHub Actions to create and approve pull requests**를 켠다. 현재 이 저장소는 꺼져 있고 PL은 켜져 있다. App 설정이 빠졌을 때 `github-actions[bot]`이 PR을 만드는 경로에 필요하다.
   - `pull_request_target` 허용 정책은 기본(차단)으로 둔다. 이 저장소의 워크플로는 이 트리거를 쓰지 않는다(위 「PR 사건의 후속」).
   - 포크 PR의 실행 승인 설정은 기본값을 유지한다. 바꾸면 PR activity 신호가 오는 시점이 달라지므로 소유자가 따로 정한다.
8. **브랜치 보호** (Settings → Branches, `main`). PL과 같게 맞춘다.
   - 필수 검사 **Textbook verification**(non-strict)
   - Require review from Code Owners
   - Dismiss stale approvals
   - `enforce_admins=false`

   현재 `main`은 보호되지 않았다. 비공개 저장소에서 브랜치 보호를 쓰려면 GitHub Pro 이상이 필요하다. CODEOWNERS 규칙(`/verso/DTBook/Translations/Ch*.lean @Maokami`)은 템플릿 `verso-translated` 프로필로 다시 렌더할 때 생긴다.
9. **Pages와 Discussions.** 위 AI 워크플로는 Discussions를 입력으로 쓰지 않는다(PL과 같다). 미답 Q&A는 `maintenance_status.py`가 집계하고, 사이트의 질문·장 토론은 `DISCUSSIONS_*` 변수로 켠다([저장소 설정 안내](repository-setup.ko.md)). Pages는 `pages.yml`이 담당한다. 게시 알림과 `close after publication`은 Pages 배포가 성공해야 동작한다. 비공개 저장소의 Pages는 유료 요금제가 필요하다. 게시된 사이트는 공개될 수 있으므로 공개 여부를 먼저 정한다.
10. **처음 확인.** 아래 순서로 실행해 본다.
    1. **Continuous reader feedback → Run workflow → smoke_test=true**로 PR 생성, App 토큰, **Textbook verification**까지 확인한다. 만들어진 `[Smoke test]` PR은 병합하지 말고 닫는다.
    2. **Continuous issue and PR triage → Run workflow**를 실행한다.
    3. **Verify maintenance dashboard publication**이 초록색인지 확인한다.

### 게시와 사이트 안 접수에 필요한 변수

- `PAGES_ENABLED=true`: Settings → Pages에서 Source를 GitHub Actions로 켠 뒤 설정한다. 비어 있으면 `pages.yml`은 빌드와 artifact 업로드만 하고 배포하지 않는다. 비공개 저장소의 Pages는 유료 플랜이 필요하고 게시본이 공개될 수 있으니 먼저 공개 범위를 정한다.
- `BOOK_SITE_URL`: 게시 주소가 `https://maokami.github.io/lean4-dependent-types/`가 아닐 때만 설정한다. 사이트 빌드와 독자 의견 상태 댓글의 문단 링크가 이 값을 쓴다.
- `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY`: 사이트 안 의견 작성 창을 켤 때만 설정한다. PL과 같은 공유 Worker·Turnstile 값을 쓰며, setup 스크립트가 PL 저장소 변수에서 복사한다. Worker의 `BOOKS`에 이 교재가 들어가야 한다(PL #116과 후속 변경, [저장소 설정 안내](repository-setup.ko.md#공유-접수-worker-의존)). 비어 있으면 작성 창은 GitHub Issue 작성 화면으로 연결된다.

## lock 파일 다시 만들기

`.github/workflows/*.md`를 고친 뒤에는 gh-aw v1.2.2로 다시 컴파일하고 비교한다.

```sh
gh extension install github/gh-aw --pin v1.2.2
gh aw compile
python3 scripts/check_workflow_locks.py
```

`check_workflow_locks.py`는 `.github`를 임시 저장소에 복사해 다시 컴파일한다. 그 결과가 커밋된 `*.lock.yml`·`.github/aw/actions-lock.json`과 바이트 단위로 같아야 한다. 새 secret이 추가되면 gh-aw가 보안 검토 경고를 출력한다. 현재 lock이 새로 참조하는 restricted secret은 `ANTHROPIC_API_KEY`와 `TEXTBOOK_APP_PRIVATE_KEY` 두 개다. PL과 같은 목록이다.

## 관련 문서

- [독자 의견에서 교재 개정까지](feedback-maintenance.ko.md)
- [Issue·PR 정리 현황](maintenance-triage.ko.md)
- [AI 제안 PR 보완](pr-revisions.ko.md)
- [자동 검토가 멈췄을 때](review-recovery.ko.md)
- 번역 절차 `docs/korean-translation.ko.md`(번역 도구와 함께 작성)
<!-- smoke test: template v0.4.1 hosted check, do not merge -->
<!-- smoke test push after opening -->
