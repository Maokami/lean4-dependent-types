# 교재 사이트 접수 운영

장 페이지의 질문·의견 창은 PL 교재(`Maokami/programming-languages`)의 접수 Worker `pl-reader-intake`, Turnstile 위젯, 접수 App `maokami-pl-reader-intake`를 함께 쓴다. Worker 배포, 비밀값, 무료 한도와 관측, 결과 불명 처리는 PL 쪽 [교재 사이트 접수 운영](https://github.com/Maokami/programming-languages/blob/curriculum-v1.2/docs/reader-intake.ko.md)이 원본이다. 이 문서는 이 저장소가 맡는 부분만 적는다.

## 이 저장소가 맡는 것

| 항목 | 위치 | 내용 |
|---|---|---|
| 접수 App 설치 범위 | GitHub **Settings → Applications → maokami-pl-reader-intake → Configure → Repository access** | 이 저장소가 들어 있어야 Worker가 Issue를 쓸 수 있다. installation ID는 PL과 같다. |
| Worker의 교재 설정 | PL `reader-intake/worker.mjs`의 `BOOKS['lean4-dependent-types']` | 장 `chapter` 01–21, 제목 `[Chapter NN]`, Issue 주소 공개, 본문 형식 `notes`. 값과 이유는 [저장소 설정 안내](repository-setup.ko.md#공유-접수-worker-의존)에 있다. 바꾸려면 PL 저장소 PR과 Worker 재배포가 필요하다. |
| Actions 변수 | **Settings → Secrets and variables → Actions → Variables** | `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY`. PL 저장소 변수와 같은 값을 쓴다. `python3 scripts/setup_repository.py --publication`이 PL에서 복사한다. 손으로 넣을 때도 값을 터미널 출력이나 명령 인자에 남기지 않는다. |
| 게시 | **Actions → Publish textbook → Run workflow** (`main`) | 변수는 빌드 때 장 HTML의 `data-intake-endpoint`, `data-intake-sitekey`로 들어간다. 변수를 바꾼 뒤에는 다시 게시해야 반영된다. 게시 주소가 기본 주소와 다르면(대소문자 포함) 빌드가 접수 창을 끈다. 그래서 지금은 `BOOK_SITE_URL`을 소문자 기본 주소 `https://maokami.github.io/lean4-dependent-types/`로 설정해 둔다(#71). |

## 켠 뒤 확인

1. `Publish textbook`이 `main`에서 성공하고 **Verify the served textbook revision**이 통과했는지 본다.
2. 공개 장 페이지(예: `https://maokami.github.io/lean4-dependent-types/chapter-01/`)의 HTML에 `data-intake-endpoint`가 있는지 본다.
3. 공개 사이트에서 제목에 `[Synthetic]`을 붙여 한 건을 제출한다. 화면의 접수 번호와 새 Issue가 같은지, 작성자가 `app/maokami-pl-reader-intake`이고 라벨이 `textbook feedback`인지, 제목이 `[Chapter NN]`으로 시작하는지, 본문에 장·언어·리비전·원문 링크가 있는지 확인한다.
4. 합성 Issue는 예약된 독자 의견 검토(`reader-feedback`, 매일 00:37 UTC) 전에 닫는다.

## 끄기

두 변수를 지우고 `Publish textbook`을 다시 실행한다. 작성 창은 GitHub Discussion·Issue 작성 화면으로 돌아간다. Worker와 Durable Object는 PL이 관리하므로 이 저장소에서는 건드리지 않는다. 이미 열린 탭이 결과를 재확인할 수 있도록 그대로 둔다.

## 접수된 의견의 처리

Worker가 만든 Issue는 정정 양식으로 연 Issue와 같은 본문 형식을 쓴다. 이후 처리(`reader-feedback` 검토, 제안 PR, 게시 확인)는 [독자 의견에서 교재 개정까지](feedback-maintenance.ko.md)를 따른다.
