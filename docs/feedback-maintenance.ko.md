# 독자 의견에서 교재 개정까지

정정 의견은 `textbook feedback` 라벨이 붙은 Issue로 받는다. 교재 문단의 정정 버튼이나 Issue 템플릿 **Textbook correction**으로 열면 장(`Session: NN`), 원문 인용, 문단 링크, 원고 리비전이 함께 전달된다. 저장소가 비공개인 동안 Issue를 열 수 있는 사람은 협업자뿐이다. 질문은 [Discussions 연동 값](#discussions-연동-값)을 설정한 게시본에서는 Discussions의 Q&A로, 설정하지 않은 게시본에서는 제목이 `[Chapter NN]`인 Issue로 받는다. 전체 자동화 목록과 활성화 조건은 [Continuous AI와 저장소 운영 자동화](continuous-ai.ko.md)에 있다.

## 자동 검토

- **Continuous reader feedback**는 아래 사건이 생기면 검토를 시작한다. 매일 00:37 UTC (09:37 KST)에도 대기열을 다시 확인한다. 예약 실행은 지연되거나 누락될 수 있다. Actions의 **Run workflow**로 수동 실행할 수도 있다.
- 실행 조건은 다음과 같다.
  - 열린 `textbook feedback` Issue가 생성·재개될 때
  - 그 Issue의 제목이나 본문이 수정될 때
  - Issue에 그 라벨이 붙을 때
  - 사람이 댓글을 작성·수정·삭제할 때

  PR 댓글, 관련 없는 라벨, 닫힌 Issue, 봇 알림은 제외한다.
- 관련 사건이 생기면 약 60초 기다린 뒤 최신 내용으로 수집한다. 한 실행이 끝날 때까지 다음 실행은 대기하고, 연속 사건은 가장 최근 대기 실행으로 모인다. 진행 중인 AI 검토는 새 댓글 때문에 취소하지 않는다.
- 한 번에 최대 세 건을 한 PR로 준비한다. 승인 대기 중인 AI 제안이 있으면 다음 제안은 기다린다. 승인하거나 거부한 것과 같은 내용은 반복 제출하지 않는다.
- 관리자가 AI 제안 PR을 Merge하거나 Close하면, 결정 알림 작업이 끝난 뒤 대기 의견을 다시 확인한다. AI 실행 뒤의 일반 후속 검사나 게시 알림으로는 재검토를 시작하지 않는다. 그래서 자동화끼리 서로를 반복 호출하지 않는다.
- AI는 커리큘럼, 해당 장의 본문·연습문제·힌트·해답·출처를 대조한다. 이 교재의 장은 Verso가 Lean 코드를 정교화하는 워크북이다. 그래서 다음을 특히 확인한다.
  - 문장이 객체언어(정의하는 작은 계산 체계)를 말하는지, 그것을 정의하는 Lean 메타언어를 말하는지
  - 규칙의 문맥·바인더·전제가 범위와 순서에 맞는지
  - 유도의 각 단계가 근거 규칙을 밝히는지
  - 산문의 주장이 옆의 Lean 진술과 일치하는지(검사한 예나 연습문제를 일반 정리라고 하지 않는지)
  - 한국어판이 있으면 영어 문단과 대응하는지

  원고를 바꾸는 제안뿐 아니라 ‘이미 반영됨’과 ‘추가 논의 필요’라는 판단도 근거와 함께 `feedback/reviews/`에 기록한다.
- AI가 쓸 수 있는 범위는 장 원고(`verso/DTBook/Ch*.lean`, `verso/DTBook/Translations/Ch*.lean`), 용어집(`verso/DTBook/Glossary.lean`), 검토 기록뿐이다. 워크플로, 비밀, 의존성, 배포 설정은 바꿀 수 없고, 직접 병합할 권한도 없다. `sorry`나 공리를 넣거나 정리를 약하게 만들지 않는다. 허용 범위 밖의 증명 변경이 필요하면 관리자 작업으로 기록한다.
- 격리된 임시 작업 공간에서는 파일 편집과 로컬 Git을 쓸 수 있다. 저장소에 쓰는 권한은 별도 `safe_outputs` 작업에만 있다. 그 작업도 허용 경로·파일 수·패치 크기를 검사한 PR 생성 하나로 제한된다. AI의 GitHub 조회 도구는 읽기 전용이다.
- **Reader correction review**는 Issue 하나에 대한 설명 초안을 미리보기로만 만드는 수동 도구다. 교재 수정 파이프라인과는 별개다.

## 기여 라이선스

기여 조건의 정본 문구는 두 교재(이 교재와 PL)가 같다. 영어: “By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.” 한국어: “기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.” 이 문구는 README, 사이트 하단 고지와 Sources 부록, 사이트 작성 창의 제출 버튼 위, PR 양식, 정정 Issue 양식(렌더되는 본문)에 있다. 두 양식은 템플릿 관리 파일이라 승인 예외를 `template-overrides.json`에 기록했다.

## 사람이 직접 고치는 경우

1. `python3 scripts/reader_feedback.py --queue`로 대기 중인 정정의 리비전 키와 원문 URL을 확인한다.
2. 원고와 함께 `feedback/reviews/<key>.json`을 제출한다. 필드는 다음과 같다.

   | 필드 | 내용 |
   |---|---|
   | `key` | 리비전 키 |
   | `source_url` | 원래 Issue URL |
   | `disposition` | `change`(원고 변경), `no-change`(원고 유지), `needs-discussion`(추가 논의) |
   | `reason_ko` | 판단 이유 |
   | `target` | 해당 판에 실제로 있는 `chapter-NN/#문단ID`. 한국어판 정정은 `ko/`로 시작한다. |
   | `sections` | 고친 절 목록 |
   | `validation` | 실제로 실행한 검사 |
   | `previous_anchors` | 독자가 공유한 이전 문단 ID를 새 문단으로 옮길 때 추가한다. |

3. PR 본문에 원문 링크와 실제 검사를 적고, 관리자가 `reader proposal` 라벨을 붙인다. 원래 Issue에서 결정을 확인할 수 있다.
4. 자동 검토가 멈춰 있으면 [한도와 복구 안내](review-recovery.ko.md)를 본다. 병합된 기록은 다음 검토에서 같은 입력에 대한 중복 제안을 막는다.

## 관리자의 승인·거부

[검토 대기 목록](https://github.com/Maokami/lean4-dependent-types/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)을 연다.

1. PR의 원래 의견 링크, 판단 근거, **Files changed**를 확인한다.
2. **Textbook verification** 검사가 초록색인지 확인한다. 이 검사는 전체 Lean/Verso 빌드와 학습 링크를 확인하고, Actions artifact `reader-preview-N`에 생성된 HTML을 남긴다. 실패하면 병합하지 말고 수정을 요청한다.
3. 사람 PR과 독자 제안 PR은 관리자가 **Merge pull request** 또는 **Squash and merge**로 병합한다.
   - `verso/DTBook/Translations/Ch*.lean`을 바꾸는 PR은 CODEOWNERS로 지정된 `@Maokami`의 **Approve**가 필요하다(브랜치 보호를 켠 뒤).
   - 변경을 갱신해 기존 승인이 무효가 되면 다시 승인한다.
   - `@Maokami`가 직접 연 PR은 스스로 승인할 수 없다. **Textbook verification** 성공을 확인한 뒤 관리자 예외로 병합한다.
4. **거부:** PR 댓글에 이유를 쓰고 **Comment and close pull request**를 누른다. 원래 Issue에는 결정 기록 링크가 갱신된다. 독자의 원래 글은 자동으로 닫거나 지우지 않는다.
5. **다시 논의:** 거부한 PR을 Reopen하거나 원래 의견에 새 설명을 추가한다. 사람이 새로 쓴 댓글이나 본문 변경은 다음 자동 검토의 대상이 된다.

원래 글의 봇 댓글 하나가 제안 생성, 승인, 거부, 게시 완료를 구분해 갱신된다. 승인만으로 게시 완료라고 표시하지 않는다.

신뢰된 후속 작업은 같은 저장소의 열린 자동 생성 독자 의견 PR에서 `change`로 기록된 Issue를 찾는다. 그리고 본문 끝의 관리 블록에 `Closes #번호`를 넣는다. `no-change`와 `needs-discussion` 기록, 본문에 출처로만 언급된 Issue는 넣지 않는다. 관리자가 PR을 병합하면 GitHub가 연결된 Issue를 닫는다. 게시가 실패해 수정본을 볼 수 없으면 원래 Issue를 **Reopen issue**로 다시 연다.

요청의 일부만 해결했다면 병합 전에 PR 본문에서 `<!-- reader-closes:start -->`부터 `<!-- reader-closes:end -->`까지 블록 전체를 지운다. 바로 앞의 별도 주석 `<!-- reader-closes:managed -->`는 남겨야 후속 작업이 블록을 다시 넣지 않는다. 출처를 남기려면 `Refs #번호`를 쓴다.

사람이 쓴 교재 PR은 `Refs #번호`로 출처를 남긴다. 게시를 확인한 뒤 Issue를 닫으려면 관리자가 열린 Issue에 `close after publication` 라벨을 붙인다. 이 경로로 닫히는 조건은 모두 충족해야 한다.

- 승인한 PR의 커밋이 성공한 Pages 게시에 포함됐다.
- 배포된 검토 기록이 모두 `change`다.
- Issue의 현재 제목·본문·사람 댓글이 검토 당시와 같다.

AI가 PR 본문의 연결 표식을 빠뜨려도 후속 작업은 `feedback/reviews/<key>.json`을 데이터로 읽어 원래 의견과 연결한다. 파일명과 키가 같은지, 출처가 이 저장소의 Issue인지 검증하며, PR 코드는 실행하지 않는다.

전용 GitHub App이 연 PR에는 일반 `pull_request` CI가 자동으로 시작된다. 기본 Actions 토큰으로 연 PR의 일반 CI는 실행 승인을 기다릴 수 있다. 어느 경우든 **Reader feedback checks and decisions**가 AI 실행이 끝난 뒤 해당 PR 커밋을 **Textbook verification**으로 검사한다. 같은 커밋의 빌드가 진행 중이면 중복 빌드를 만들지 않는다. 실패한 빌드는 새 독자 댓글만으로 다시 시도하지 않는다. 수정 커밋을 올리거나 **Reader feedback checks and decisions → Run workflow**로 재시도한다.

## 운영과 확인

Issue·PR의 해결 후보, 중복, 승인 대기, 운영 장애는 변수 `MAINTENANCE_ISSUE`가 가리키는 **[Maintenance] Issue·PR 정리 현황** Issue에서 확인한다. 이 자동화는 원고를 고치거나 항목을 닫지 않는다. [실행 조건과 관리자 결정 방법](maintenance-triage.ko.md)을 참고한다.

AI 실행에는 저장소 secret `ANTHROPIC_API_KEY`가 필요하다. PR 생성은 [전용 GitHub App](#github-app-설정)의 설치 권한을 쓴다. App 없이 기본 Actions 토큰을 쓰려면 **Actions → General → Workflow permissions → Allow GitHub Actions to create and approve pull requests**를 켜야 한다. 개인 토큰은 원고나 사이트에 넣지 않는다.

AI 실행 상한은 20분, 35턴, 주 세션 USD 2다. gh-aw의 위협 검사 비용과 Actions 사용량까지 포함한 총비용 상한은 아니다. 자동 실행은 UTC 하루 6회로 제한한다. 의견이 없거나 검토 대기 PR이 있으면 AI를 호출하지 않는다. 워크플로 파일을 바꿀 때는 `gh aw` v1.2.2로 다시 컴파일한다.

정상 동작은 **Continuous reader feedback → Run workflow → smoke_test=true**로 확인한다. 교재 대신 검사용 JSON 하나만 담은 `[Smoke test]` PR이 생긴다. `Textbook verification` 성공을 확인한 뒤 **병합하지 말고 Close**한다. 이 검사는 실제 독자 글에 알림을 쓰지 않는다.

PR 생성 권한이 없으면 gh-aw 1.2.2는 `fallback-as-issue: false`여도 대체 Issue를 만들고 실행을 초록색으로 끝낼 수 있다. 그래서 후속 검사는 이를 실패로 표시하고, 대체 Issue가 열려 있는 동안 일반 AI 검토를 멈춘다. 다시 시작하는 순서는 다음과 같다.

1. PR 생성 권한을 복구한다.
2. `smoke_test=true`로 다시 확인한다.
3. 기존 대체 Issue를 닫는다.

자동 검사 통과는 수학적·교육적 타당성에 대한 최종 승인이 아니다. 그 판단은 관리자가 PR에서 한다.

## 교재 게시 위치

게시 주소는 `https://maokami.github.io/lean4-dependent-types/`로 예정되어 있다. Pages 설정과 `pages.yml`이 기본 브랜치에 들어오기 전에는 게시 알림과 `close after publication` 종료가 동작하지 않는다. 그 전까지 원래 글의 봇 댓글은 ‘관리자가 승인했습니다. 교재 게시를 기다립니다.’에 머문다.

## Discussions 연동 값

PL 교재처럼 질문을 Q&A Discussion으로 받고 장마다 giscus 댓글창을 붙이려면 저장소 변수 세 개가 모두 필요하다. `pages.yml`이 빌드와 `check_study.py`에 넘긴다. 하나라도 비어 있으면 빌드 로그에 경고를 남기고 질문을 `[Chapter NN]` Issue로 받는 지금 화면을 만든다. 형식이 틀린 값은 빌드를 실패시킨다.

| 변수 | 값 | 쓰는 곳 |
|---|---|---|
| `DISCUSSIONS_REPO_ID` | 저장소 node ID (`R_…`) | giscus `data-repo-id` |
| `DISCUSSIONS_CATEGORY_ID` | **Q&A** 범주 ID (`DIC_…`) | 질문 목록의 범주 확인, 질문별 댓글창 |
| `DISCUSSIONS_CHAPTER_CATEGORY_ID` | **General** 범주 ID (`DIC_…`) | 장 토론 giscus `data-category-id` |

장 토론을 Q&A가 아닌 General에 두는 이유는 PL과 같다. giscus가 만드는 `Chapter NN · 장 제목` 글이 Q&A에 있으면 정리 현황의 미답 질문 표에 섞인다.

먼저 저장소를 공개하고 **Settings → General → Features → Discussions**를 켠다. 기본 범주 **Q&A**(slug `q-a`)와 **General**의 이름을 바꾸지 않는다. 교재 질문 링크와 목록이 이 slug와 이름을 쓴다. 댓글을 교재에서 쓰려면 [giscus App](https://github.com/apps/giscus)을 이 저장소에 설치한다. 그다음 값을 읽는다.

```sh
gh api graphql -f o=Maokami -f n=lean4-dependent-types -f query='
query($o:String!,$n:String!){repository(owner:$o,name:$n){
  id hasDiscussionsEnabled discussionCategories(first:25){nodes{id name slug}}}}'
```

`data.repository.id`가 `DISCUSSIONS_REPO_ID`, `slug`가 `q-a`인 범주의 `id`가 `DISCUSSIONS_CATEGORY_ID`, `name`이 `General`인 범주의 `id`가 `DISCUSSIONS_CHAPTER_CATEGORY_ID`다. [giscus.app](https://giscus.app)에서 저장소와 범주를 고르면 생성되는 스크립트의 `data-repo-id`, `data-category-id`도 같은 값이다. 등록은 `gh variable set DISCUSSIONS_REPO_ID --repo Maokami/lean4-dependent-types --body R_…`처럼 한다. 다음 `main` 게시부터 반영되며, 바로 반영하려면 **Publish textbook → Run workflow**를 실행한다.

질문 목록과 최근 의견 목록은 GitHub API를 로그인 없이 읽으므로 저장소가 공개일 때만 표시된다. Discussions의 질문과 댓글은 자동 정정 검토 대상이 아니다. 답이 없는 Q&A는 정리 현황 Issue의 미답 질문 표에 나온다. 교재 수정이 필요하면 원래 댓글의 영구 링크를 넣어 정정 Issue를 연다.

## PR 연결 표식

자동 검토는 접수한 항목마다 다음 두 줄을 PR 본문에 넣는다. KEY는 접수한 리비전의 지문, KIND는 issue 또는 discussion, NUMBER는 원래 글 번호다. gh-aw가 워크플로 프롬프트의 HTML 주석을 지우므로, 에이전트는 이 문서의 원본에서 형식을 읽는다.

```html
<!-- reader-feedback: KEY -->
<!-- reader-source: KIND:NUMBER -->
```

## PR 보완 요청

관리자는 PR 댓글 `/revise 수정할 내용`이나 현재 커밋에 대한 **Request changes**로 같은 PR의 보완을 AI에게 맡길 수 있다. 일반 PR 댓글을 독자 의견으로 수집하는 경로와는 별개다. 자세한 내용은 [PR 보완 안내](pr-revisions.ko.md)를 따른다.

## GitHub App 설정

owner 결정에 따라 교재마다 App을 새로 만들지 않는다. PL 교재와 공유하는 App을 이 저장소에도 설치한다. 저장소가 신뢰하는 App 로그인은 `maokami-pl-textbook[bot]`이다.

1. App 설정의 **Install App**에서 **Only select repositories**에 `lean4-dependent-types`를 추가한다. Webhook은 끈 상태로 둔다.
2. 저장소 **Settings → Secrets and variables → Actions**에 다음을 등록한다. PL과 같은 App이면 값도 같다.
   - repository variable `TEXTBOOK_APP_CLIENT_ID`: Client ID
   - repository secret `TEXTBOOK_APP_PRIVATE_KEY`: PEM 키 전체(줄바꿈 포함)
3. 새 App은 만들지 않는다. 만약 정책이 바뀌어 별도 App을 쓰면 slug가 달라진다. 그때는 신뢰 목록과 병합·dispatch 검사를 고친 PR을 먼저 기본 브랜치에 병합한다. 고칠 위치는 [Continuous AI 문서](continuous-ai.ko.md#활성화-전-소유자-작업) 4항에 있다.

| 저장소 권한 | 수준 | 사용처 |
|---|---|---|
| Contents | 읽기·쓰기 | 번역·독자 의견 PR 생성, 번역 병합 |
| Pull requests | 읽기·쓰기 | PR 생성과 라벨 |
| Actions | 읽기·쓰기 | 사람 PR 사건의 triage 요청 |
| Metadata | 읽기(자동) | 저장소 식별 |
| Workflows 및 기타 권한 | 접근 없음 | 필요 없음 |

App 설정 상태에 따라 동작이 달라진다.

- variable이나 secret 중 하나라도 비어 있으면 발급 단계를 건너뛰고 `github-actions[bot]`이 PR을 만든다.
- 둘 다 등록했는데 발급이 실패하면 해당 job이 실패한다.
- 발급된 App의 slug가 다르면 번역 병합과 triage 요청이 **Verify GitHub App identity**에서 멈춘다.

키를 교체할 때는 다음 순서를 지킨다.

1. 새 키를 생성한다.
2. repository secret을 새 키로 바꾼다.
3. 다음 App 토큰 발급이 성공하는지 확인한다.
4. 이전 키를 삭제한다.
