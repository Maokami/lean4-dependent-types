# 교재 사이트 접수 운영

장 페이지의 질문·의견 창은 PL 교재(`Maokami/programming-languages`)의 접수 Worker `pl-reader-intake`, Turnstile 위젯, 접수 App `maokami-pl-reader-intake`를 함께 쓴다. Worker 배포, 비밀값, 무료 한도와 관측, 결과 불명 처리는 PL 쪽 [교재 사이트 접수 운영](https://github.com/Maokami/programming-languages/blob/curriculum-v1.2/docs/reader-intake.ko.md)이 원본이다. 이 문서는 이 저장소가 맡는 부분만 적는다.

## 이 저장소가 맡는 것

| 항목 | 위치 | 내용 |
|---|---|---|
| 접수 App 설치 범위 | GitHub **Settings → Applications → maokami-pl-reader-intake → Configure → Repository access** | 이 저장소가 들어 있어야 Worker가 Issue를 쓸 수 있다. installation ID는 PL과 같다. |
| Worker의 교재 설정 | PL `reader-intake/worker.mjs`의 `BOOKS['lean4-dependent-types']` | 장 `chapter` 01–09(2판 교체에 맞춰 `units`를 `/^0[1-9]$/`로 갱신한다. PL 쪽 갱신 전에는 01–21을 받는다), 제목 `[Chapter NN]`, Issue 주소 공개, 본문 형식 `notes`. 값과 이유는 [저장소 설정 안내](repository-setup.ko.md#공유-접수-worker-의존)에 있다. 바꾸려면 PL 저장소 PR과 Worker 재배포가 필요하다. |
| Actions 변수 | **Settings → Secrets and variables → Actions → Variables** | `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY`. PL 저장소 변수와 같은 값을 쓴다. `python3 scripts/setup_repository.py --publication`은 게시 주소가 기본 주소이고, 운영자가 "Worker의 `BOOKS`에 이 교재가 배포됐고 접수 App에 이 저장소를 추가했다"는 질문에 `y`로 답할 때만 PL에서 두 값을 복사한다. 손으로 넣을 때도 값을 터미널 출력이나 명령 인자에 남기지 않는다. |
| 게시 | **Actions → Publish textbook → Run workflow** (`main`) | 변수는 빌드 때 장 HTML의 `data-intake-endpoint`, `data-intake-sitekey`로 들어간다. 변수를 바꾼 뒤에는 다시 게시해야 반영된다. 게시 주소가 기본 주소와 다르면 빌드가 접수 창을 끈다. 변수가 없으면 `pages.yml`은 빈 값을 넘기고 `study.py`가 소문자 기본 주소 `https://maokami.github.io/lean4-dependent-types/`를 쓴다. 호스트는 대소문자를 가리지 않고 비교하므로 `https://Maokami.github.io/…`처럼 대문자 호스트를 명시해도 같은 기본 주소로 본다([#71](https://github.com/Maokami/lean4-dependent-types/issues/71)). #71 수정 전에 임시로 명시한 `BOOK_SITE_URL`은 이 수정이 `main`에 게시된 뒤 지운다. 그 뒤로는 [Continuous AI 안내](continuous-ai.ko.md)대로 기본 주소이면 이 변수를 생략한다. |

## 켠 뒤 확인

1. `Publish textbook`이 `main`에서 성공하고 **Verify the served textbook revision**이 통과했는지 본다.
2. 공개 장 페이지(예: `https://maokami.github.io/lean4-dependent-types/chapter-01/`)의 HTML에 `data-intake-endpoint`가 있는지 본다.
3. 공개 사이트에서 제목에 `[Synthetic]`을 붙여 한 건을 제출한다. 화면의 접수 번호와 새 Issue가 같은지, 작성자가 `app/maokami-pl-reader-intake`이고 라벨이 `textbook feedback`인지, 제목이 `[Chapter NN]`으로 시작하는지, 본문이 아래 `notes` 형식인지 확인한다.
4. 확인이 끝나면 합성 Issue를 바로 닫는다. 봇이 연 Issue는 독자 의견 검토를 시작하지 않는다. 하지만 사람이 다른 `textbook feedback` Issue에 댓글을 달거나 검토를 수동·예약 실행하면, 그때 열려 있는 합성 Issue도 검토 대상이 된다.

## 끄기

두 변수를 지우고 `Publish textbook`을 다시 실행한다. 작성 창은 GitHub Discussion·Issue 작성 화면으로 돌아간다. Worker와 Durable Object는 PL이 관리하므로 이 저장소에서는 건드리지 않는다. 이미 열린 탭이 결과를 재확인할 수 있도록 그대로 둔다.

## 접수된 의견의 처리

Worker는 `notes` 형식으로 본문을 만든다. 순서는 제출한 글, 인용한 문단(`> …`, 고른 경우만), 원문 위치 URL, `Session: NN`, `Edition: en|ko`, `Revision: <커밋>`, `Kind: question|correction`, `<!-- reader-intake: … -->` 표식이다. 장 번호 필드 이름은 PL과 같은 `Session`이다. GitHub 정정 양식(`.github/ISSUE_TEMPLATE/correction.md`)으로 연 Issue는 이와 다르다. 그 Issue도 `Session: NN` 줄은 같지만, 본문은 「Passage link and manuscript revision」, 「Current wording or mathematical statement」, 「Suggested change and reason」 칸으로 쓴다. 두 경로 모두 `textbook feedback` 라벨이 붙어 같은 후속 검토로 들어간다. 이후 처리(`reader-feedback` 검토, 제안 PR, 게시 확인)는 [독자 의견에서 교재 개정까지](feedback-maintenance.ko.md)를 따른다.
