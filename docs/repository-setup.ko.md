# 저장소 설정 안내: secrets, variables, GitHub App

이 문서는 소유자가 Continuous AI와 게시를 켜기 위해 저장소에 넣을 값을 한 번에 설정하는 방법이다. 대부분은 `scripts/setup_repository.py`가 묻고 넣는다. 이 교재는 GitHub App과 독자 의견 접수 Worker를 새로 만들지 않고 PL 교재의 것을 공유한다(owner 결정). 공유 값은 스크립트가 PL 저장소 변수에서 읽어 온다. owner 계정이 꼭 해야 하는 일은 아래 「owner만 할 수 있는 일」의 최소 목록뿐이다. 각 workflow가 이 값을 어디에 쓰는지는 [Continuous AI 안내](continuous-ai.ko.md)에 있다.

## owner만 할 수 있는 일

| 언제 | 할 일 | 이유 |
|---|---|---|
| 병합 직후 | 공유 자동화 App `maokami-pl-textbook`의 설치 범위에 이 저장소를 추가한다([설치 화면](https://github.com/apps/maokami-pl-textbook/installations/new) → Configure → Only select repositories). | App 설치는 계정 소유자만 바꿀 수 있다. |
| 병합 직후 | 스크립트가 묻는 두 secret을 입력한다: `ANTHROPIC_API_KEY`, 같은 App의 `.pem`(`TEXTBOOK_APP_PRIVATE_KEY`). | GitHub는 secret 값을 다른 저장소로 복사하거나 다시 보여 주지 않는다. |
| 공개 전환 뒤 | Pages(Source: GitHub Actions)와 Discussions를 켜고, [giscus App](https://github.com/apps/giscus)에 이 저장소를 추가한다. | 저장소 설정과 App 설치다. 공개 전환 자체는 owner 승인 뒤 PM이 한다. |
| 사이트 안 접수를 켤 때 | 공유 접수 App `maokami-pl-reader-intake`의 Repository access에 이 저장소를 추가한다(GitHub Settings → Applications → Configure). | 접수 Worker가 이 저장소에 Issue를 쓰는 권한이다. |

새로 만들 App, Worker, Turnstile 위젯, Cloudflare 비밀값은 없다. Turnstile은 같은 호스트 `maokami.github.io`라 허용 도메인을 바꿀 필요가 없다. 접수 Worker가 이 교재를 받으려면 Worker의 `BOOKS` 표에 이 교재 한 줄이 들어가 배포돼야 한다. 이 변경은 PL 저장소 소관이다(아래 「공유 접수 Worker 의존」).

## 한 줄 요약

PR #55가 `main`에 병합된 뒤, 저장소 관리자 계정으로 `gh auth login`이 된 컴퓨터의 체크아웃 루트에서 다음을 실행한다.

```sh
python3 scripts/setup_repository.py
```

스크립트는 값을 하나씩 묻는다. secret은 화면에 보이지 않게 입력받는다. 그다음 설정할 항목의 이름과 출처만 보여 주고, `yes`를 입력해야 적용한다. 값은 `gh`의 표준 입력으로만 전달하므로 명령줄 인자, 셸 기록, 화면 출력에 남지 않는다. 먼저 `--dry-run`으로 계획만 볼 수 있고, `--verify`로 설정된 이름을 확인할 수 있다.

## 준비물: 무엇을 어디서 얻는가

| 값 | 종류 | PL에서 재사용? | 얻는 곳 | 스크립트가 묻는 방식 |
|---|---|---|---|---|
| `ANTHROPIC_API_KEY` | secret | 같은 키를 써도 되고 새로 만들어도 된다. GitHub는 secret 값을 다시 보여 주지 않으므로, PL 저장소에서 복사할 수는 없다. | [console.anthropic.com](https://console.anthropic.com) → Settings → API Keys → Create Key. `sk-ant-`로 시작한다. 사용량을 따로 보려면 이 저장소용 키를 새로 만든다. | 숨김 입력 |
| `TEXTBOOK_APP_PRIVATE_KEY` | secret | 재사용. PL과 같은 GitHub App `maokami-pl-textbook`을 쓴다. | 처음 받은 `.pem` 파일이 있으면 그 파일을 쓴다. 없으면 GitHub → Settings → Developer settings → GitHub Apps → `maokami-pl-textbook` → General → Private keys → **Generate a private key**로 새 `.pem`을 받는다. 새 키를 만들어도 기존 키는 유지된다. PL 저장소의 secret은 바꿀 필요 없다. | `.pem` 파일 경로 |
| `TEXTBOOK_APP_CLIENT_ID` | variable | 재사용 | 같은 App 설정의 General → Client ID. 스크립트가 PL 저장소 변수에서 자동으로 읽어 기본값으로 쓴다. | Enter면 PL 값 복사 |
| `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS` | variable | 재사용(PL 값 `500`) | gh-aw의 하루 AI 크레딧 상한이다. 1 AIC = USD 0.01이므로 500은 하루 약 USD 5다. | Enter면 PL 값 |
| `TEXTBOOK_AI_MODE` | variable | 새로 정함 | `auto`면 사건과 예약으로 자동 실행된다. `manual`이면 사람이 시작한 실행(Run workflow, 사람의 재실행, `/revise`)만 모델을 부르고 사건·예약은 기다린다. `off`면 모두 멈춘다. 아래 「설정 후 확인」의 수동 스모크는 `manual`에서도 실행된다. 스크립트를 다시 실행하면(예: `--publication`) 현재 값을 기본값으로 보여 주고, 다른 값을 직접 입력할 때만 바꾼다. 계획에는 `현재 값 → 새 값`으로 표시한다. 처음 며칠은 `manual`로 시작해도 된다. | 기본 `auto` |
| `MAINTENANCE_ISSUE` | variable | 새로 만듦 | 스크립트가 제목이 정확히 `[Maintenance] Issue·PR 정리 현황`인 Issue를 찾고, 없으면 만든 뒤 그 번호를 넣는다. | 자동 |
| 라벨 4개 | 저장소 라벨 | 새로 만듦 | `textbook feedback`, `reader proposal`, `close after publication`, `translation: retry` | 자동 |
| Actions 권한 | 저장소 설정 | PL과 같게 | 기본 토큰은 read, "Allow GitHub Actions to create and approve pull requests"는 켠다. | 자동 |
| `main` 브랜치 보호 | 저장소 설정 | PL과 같게 | 필수 검사 **Textbook verification**(strict 아님), Code Owners 리뷰, 오래된 승인 무효화, 관리자 예외 허용. 비공개 저장소는 GitHub Pro 이상이 필요하다. 실패해도 나머지 설정은 계속 적용된다. | y/n |

### 게시 단계 값 (`--publication`)

저장소를 공개로 바꾸고 Pages와 Discussions를 켠 뒤, 같은 스크립트를 `--publication`과 함께 다시 실행한다. 공개 전환은 [원서 이용 조건 점검](licensing.ko.md)을 owner가 승인한 뒤에 한다.

| 값 | 얻는 곳 | 스크립트가 하는 일 |
|---|---|---|
| `PAGES_ENABLED=true` | Settings → Pages → Build and deployment → Source를 **GitHub Actions**로 바꾼 뒤 | 변수를 `true`로 넣는다. 이 값이 없으면 `pages.yml`은 빌드와 artifact 업로드만 한다. |
| `BOOK_SITE_URL` | 기본 주소 `https://maokami.github.io/lean4-dependent-types/`를 쓰면 필요 없다. 사용자 도메인을 쓸 때만 입력한다. 사용자 도메인에서는 사이트 안 접수를 쓸 수 없다(아래 지원 범위). | 입력한 경우만 넣는다. 사용자 도메인이면 접수 변수를 등록하지 않고 경고한다. 이미 접수 변수가 있으면 아무것도 쓰지 않고 멈춘다. |
| `DISCUSSIONS_REPO_ID`, `DISCUSSIONS_CATEGORY_ID`, `DISCUSSIONS_CHAPTER_CATEGORY_ID` | Settings → General → Features → **Discussions**를 켠다. 기본 범주 **Q&A**(독자 질문)와 **General**(장 토론 댓글)이 있는지 확인하고, 두 범주의 이름과 Q&A의 slug `q-a`를 바꾸지 않는다. 장 토론 댓글을 쓰려면 [giscus App](https://github.com/apps/giscus)도 이 저장소에 설치한다. | GitHub GraphQL에서 저장소 ID, Q&A 범주 ID, General 범주 ID를 읽어 넣는다. 세 값이 모두 있어야 사이트가 Discussions 방식으로 빌드되고, 하나라도 없으면 질문이 `[Chapter NN]` Issue로 열린다. |
| `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY` | 선택. PL 교재와 같은 공유 Worker(`https://pl-reader-intake.almost97sloth.workers.dev/submit`)와 Turnstile 위젯을 쓴다. 공유 Worker가 이 교재를 받도록 배포되고 접수 App에 이 저장소를 추가한 뒤에만 켠다. 값이 없으면 작성 창은 GitHub Issue·Discussion 작성 화면으로 연결된다. | owner가 준비됐다고 답하면 PL 저장소 변수에서 두 값을 읽어 그대로 넣는다. |

## 공유 접수 Worker 의존

사이트 안 접수는 PL 저장소의 공유 Worker가 받는다. 교재별 `BOOKS` 설정은 [Maokami/programming-languages#116](https://github.com/Maokami/programming-languages/pull/116)으로 병합됐고, PL `main`의 `reader-intake/worker.mjs`에 이 교재 항목이 있다. 1판 게시본에서 실제 접수가 동작함을 #67에서 확인했다(#70). 10장 공개 전 [PL #155](https://github.com/Maokami/programming-languages/pull/155)의 01–11 범위를 병합하고 공유 Worker를 재배포한다. PL 절차에 따라 새 배포가 운영 트래픽을 받는 것을 확인한 뒤 10장 PR을 병합한다. 대기 중인 11장은 범위 안에 있어도 게시 위치 파일이 없어 접수할 수 없다.

```js
'lean4-dependent-types': {
  repository: 'Maokami/lean4-dependent-types', site: '/lean4-dependent-types',
  unit: 'chapter', units: /^(0[1-9]|1[01])$/, title: 'Chapter',
  publicIssues: true, format: 'notes', object: 'lean4-dependent-types',
},
```

- `format: 'notes'`: 이 교재의 정정 양식과 독자 의견 workflow가 PL과 같은 `Session: NN … Kind … <!-- reader-intake: … -->` 본문을 읽기 때문이다.
- `title: 'Chapter'`: 사이트 검색이 `[Chapter NN]` 제목을 찾기 때문이다.
- `publicIssues: true`: 공개 전환 뒤를 전제로 한다. 비공개인 동안 켜면 `false`로 둔다.
- 사이트의 작성 창(`verso/static/composer.js`)은 요청에 `book: 'lean4-dependent-types'`와 `chapter`를 보낸다. 장마다 `reader-location.json`도 게시한다.

**지원 범위.** 이 저장소가 보장하는 것은 사이트 쪽 요청 형식과 설정 값이다. 실제 접수(Turnstile 확인, Worker의 원문 위치 확인, Issue 생성)는 PL Worker의 `BOOKS` 항목과 배포에 달려 있다. 그래서 스크립트는 owner가 배포를 확인했다고 답할 때만 두 변수를 넣는다. 두 변수가 없으면 작성 창은 GitHub 작성 화면으로 연결되므로, 기본 게시와 정정 제안에는 이 옵션이 필요 없다. 스크립트와 사이트 빌드는 같은 형식 검사를 쓴다. 주소는 `https://<이름>.<계정>.workers.dev/submit`이어야 하고 site key는 영숫자·`_`·`-` 10–100자여야 한다. 다른 값이면 스크립트는 아무것도 쓰지 않고 멈추며, 빌드는 실패한다. **사용자 도메인은 지원 범위 밖이다.** 공유 Worker(PL #116)는 `https://maokami.github.io` Origin과 이 교재의 고정 경로 `/lean4-dependent-types`에서 온 요청만 받는다. 그래서 `BOOK_SITE_URL`이 기본 주소가 아니면 스크립트는 접수 변수를 등록하지 않는다. 사이트 빌드도 경고를 남기고 작성 창을 GitHub 작성 화면 방식으로 만든다. 사용자 도메인에서 접수를 받으려면 PL 쪽 Worker의 허용 Origin과 원문 경로를 바꿔야 한다.

**질문이 가는 곳.** PL과 같다.

| 설정 | 작성 창의 질문 | 작성 창의 정정 | 장 끝 토론·질문 목록 |
|---|---|---|---|
| 접수 변수 없음, Discussions 변수 없음 | `[Chapter NN]` Issue 작성 화면 | 정정 Issue 작성 화면 | Issue 검색 링크 |
| 접수 변수 없음, Discussions 변수 있음 | Q&A Discussion 작성 화면 | 정정 Issue 작성 화면 | giscus(General)와 Q&A 목록 |
| 접수 변수 있음(Discussions와 무관) | Worker가 `[Chapter NN]` Issue로 접수 | Worker가 Issue로 접수 | Discussions 변수가 있으면 giscus와 Q&A 목록 |

접수 변수가 있으면 작성 창의 질문도 Worker를 거쳐 Issue가 된다. Q&A Discussion은 장 끝 목록과 GitHub에서 직접 연 질문에 쓰인다.

## 브라우저에서 할 일: GitHub App 설치

1. [App 설치 화면](https://github.com/apps/maokami-pl-textbook/installations/new)을 연다. 이미 설치되어 있으면 **Configure**를 누른다.
2. **Only select repositories**에서 `Maokami/lean4-dependent-types`를 추가하고 **Save**를 누른다.
3. 권한 요청 화면이 나오면 Contents·Pull requests·Actions 읽기/쓰기, Metadata 읽기가 맞는지 확인한다.

App을 설치하지 않아도 workflow는 기본 `GITHUB_TOKEN`으로 동작한다. 다만 bot이 만든 PR이 다음 workflow를 자동으로 깨우지 못해, 보정기가 늦게 이어 준다.

## 설정 후 확인

1. `python3 scripts/setup_repository.py --verify`로 secret·variable 이름이 모두 ✓인지 본다. 값은 출력되지 않는다.
2. Actions → **Continuous reader feedback** → Run workflow → `smoke_test`를 `true`로 실행한다. 다음을 확인한다.
   - `[Smoke test]` PR이 만들어진다.
   - PR 작성자가 `maokami-pl-textbook[bot]`이면 App 설치도 확인된 것이다.
   - **Textbook verification**이 통과한다.

   이 PR은 병합하지 말고 닫는다.
3. Actions → **Continuous issue and PR triage** → Run workflow를 실행한다. 대시보드 Issue 본문이 갱신되고 **Verify maintenance dashboard publication**이 초록색이면 정상이다.
4. 게시 단계 뒤에는 `main`에 push하거나 Actions → **Publish textbook** → Run workflow를 실행한다. Settings → Pages에 표시된 주소에서 교재가 열리는지 확인한다. 장 끝의 **질문하기**는 켠 경로에 따라 다음처럼 동작해야 한다(위 「질문이 가는 곳」 표와 같다).
   - 접수 변수 없음, Discussions 변수 있음: **질문하기**는 Q&A Discussion 작성 화면, **정정 제안**은 정정 Issue 작성 화면을 연다. 장 끝에 giscus 댓글창과 Q&A 목록이 보인다.
   - 접수 변수 있음(기본 주소일 때만 가능): 작성 창에 Turnstile과 **의견 보내기**가 보이고, 질문과 정정 모두 공유 Worker가 `[Chapter NN]` Issue로 접수한다. 접수 번호가 표시되면 성공이다. Q&A Discussion은 만들어지지 않는다.
   - 둘 다 없음: 질문과 정정 모두 GitHub Issue 작성 화면을 연다.
5. 실패하면 실행 화면의 요약에 원인이 적힌다. 키 없음, 대시보드 미설정, 하루 상한 도달이 흔한 원인이다. 사용량 한도나 결제 문제는 [자동 검토가 멈췄을 때](review-recovery.ko.md)를 따른다.

## 되돌리기

- secret·variable 삭제: `gh secret delete NAME`, `gh variable delete NAME`. 모든 AI 실행을 즉시 멈추려면 `TEXTBOOK_AI_MODE`를 `off`로 바꾸거나 `ANTHROPIC_API_KEY`를 지운다. `manual`은 자동 실행만 멈춘다.
- 게시 중단: `PAGES_ENABLED`를 지운다. 이미 게시된 사이트는 Settings → Pages에서 내린다.
