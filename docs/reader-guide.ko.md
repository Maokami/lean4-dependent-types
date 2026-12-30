# 교재 이용 안내

영어 원문을 기준으로 읽고, 장 제목 아래에서 **English / 한국어**를 전환할 수 있다. 번역 갱신 대기 표시가 있으면 같은 위치의 영어 원문이 열린다. 문단 링크와 질문·정정 기록은 두 언어에서 공유한다.

## 한 장을 읽는 순서

교재는 4부 11장이다. 1부(1–3장)는 단순한 언어의 실행과 타입, 2부(4–7장)는 값에 의존하는 타입, 3부(8–9장)는 양방향 타입 검사기와 그 건전성, 4부(10–11장)는 자연수 귀납과 합류성·의존 언어의 실행 안전성을 다룬다. 신호 판독기라는 예 하나가 장을 따라 자라므로 순서대로 읽는다.

각 장은 3문단 안내 카드(`이 장에서` · `선수 지식` · `이어지는 내용`), 핵심 용어 카드, 도입 문단과 번호 붙은 절로 이어진다. 정의와 정리는 본문의 Lean 블록으로 함께 나오고, 책을 빌드할 때 모두 검사된다. 원서와 논문의 출처는 그 내용을 쓰는 문단에서 절·쪽과 함께 밝힌다. 용어의 뜻은 본문 첫 등장 팝오버나 목차의 **Glossary / 용어집**에서 찾는다.

## Lean 실습 (브라우저 워크북과 독립 `.lean` 시트)

각 장 본문 아래, 이전·다음 장 버튼 위에 **Exercises and homework / 연습과 과제** 패널이 있다. 세 링크로 독립 Lean 파일을 내려받거나, 같은 패널의 브라우저 워크북 카드로 페이지 안에서 바로 실습할 수 있다.

| 링크 | 파일 | 내용 |
|---|---|---|
| **Exercise sheet / 연습 시트** | `chapter-NN-exercise.lean` | 본문을 따라가며 푸는 문제 |
| **Homework sheet / 과제 시트** | `chapter-NN-homework.lean` | 장의 결과를 넓히는 문제 |
| **Solutions / 해답** | `chapter-NN-solutions.lean` | 두 시트와 같은 선언 머리를 가진 완전한 증명 |

### 브라우저 안 IndexedDB 자동 저장 워크북

- 연습 시트와 과제 시트 카드에서 **Start practice here / 여기서 실습 시작**(저장된 초안이 있으면 **Resume practice / 이어서 열기**)을 누르면 장 페이지 안에서 Lean 편집기가 열리고, **Open in new tab / 새 탭에서 열기**(`static/workbook.html`)로 전체 화면 편집기를 열 수도 있다.
- 작성 중인 코드는 이 브라우저의 IndexedDB(`textbook-workbook-v1`, 시트당 최대 512 KiB, 교재당 최대 20 MiB)에 자동 저장되며, 판(`en`/`ko`)·장·시트·초기 코드 해시 단위로 관리된다. 초기 코드로 되돌리기, 이전 리비전 초안 복원, `.lean` 파일 내보내기를 모두 브라우저 안에서 지원한다.
- **구형 `workbook.js` URL 길이 한계 해소:** 비공개 저장소 시절의 구형 `workbook.js`는 시작 파일 전체를 `live.lean-lang.org` URL 해시(`#code=…`)에 실어 보냈기 때문에 앞 장 정의가 누적되는 후반부 장에서 URL 길이 한계에 걸렸다. 공개 GitHub Pages 전환 이후 vNext 워크북(`verso/sheets.py` + `static/workbook-views.mjs` + `static/workbook-drafts.mjs`)은 각 시트의 디스크립터(`workbooks/chapter-NN-{exercise,homework}-{en,ko}.json`)가 가리키는 공개 정적 시트(`lean/chapter-NN-….lean`)를 동일 출처 `fetch`로 읽어 온 뒤, 자체 호스팅 `lean4web` Playground iframe과 `postMessage` 프로토콜로 초기 코드·자동 저장 초안을 주고받는다. 따라서 긴 독립 시트에서도 URL 길이 제한이 발생하지 않으며, 공식 `live.lean-lang.org` 링크는 초기 코드 확인용 보조 경로로만 함께 제공된다.

### 로컬에서 독립 `.lean` 파일로 검사하기

한국어판에서 내려받는 시트(`lean/ko/chapter-NN-….lean`)는 영어판과 같은 Lean 코드에 한국어 주석을 단다. 시트는 가져오기(`import`) 없이 Lean 핵심 라이브러리만 쓰는 독립 파일이며, 공유 언어(`Lang/`)와 장 데모(`Demo/`), 앞선 의존 장의 정의를 파일 안에 순서대로 펼쳐 넣었다. [elan](https://lean-lang.org/install/)으로 이 책과 같은 `leanprover/lean4:v4.36.0`을 설치한 뒤 프로젝트 설정 없이 `lean chapter-05-exercise.lean`처럼 바로 검사할 수 있다. 각 `sorry`를 증명이나 정의로 바꾸고 `sorry` 경고 외의 오류 없이 검사되는지 본다. 막히면 해답 파일의 같은 이름 선언을 본다.

## 질문하거나 정정을 제안할 때

본문을 읽다가 걸리는 문장을 선택하거나 문단 옆 거터 도구막대를 열면 메뉴가 나타난다. 수식을 선택하기 어려우면 장 끝의 **Choose a passage / 문단 선택**을 누르고 문단을 고른다.

| 하고 싶은 일 | 교재에서 하는 방법 |
|---|---|
| 동료에게 같은 문단 보여 주기 | **Copy passage link / 문단 링크 복사**를 눌러 공유한다. 링크를 열면 해당 문단이 강조되며, 원고가 바뀌어 문단이 옮겨졌으면 매핑된 새 문단이나 절의 처음으로 이동한다. |
| 질문 남기기 | 문장을 선택하고 **Ask a question / 질문 남기기**(또는 장 끝 **질문하기**)를 누른다. |
| 오타, 수식 오류, 설명 수정 제안하기 | **Suggest a correction / 정정 제안**을 누르고 어떤 표현을 어떻게 바꾸면 좋을지 쓴다. |
| 나중에 다시 볼 문단 표시·메모하기 | **Save on this device / 이 기기에 저장** 또는 하이라이트·메모를 남긴다. 저장한 문단과 메모는 현재 브라우저에만 보관되며 Markdown/JSON으로 백업할 수 있다. |

질문과 정정 제안 작성 창(`composer.js`)에서 **제목**에는 목록에 보일 요점을 한 줄로, **본문**에는 설명을 적는다. 선택한 문단과 장·언어·원고 리비전은 자동으로 붙는다. 본문의 수식을 다시 쓰려면 **Insert a formula → From this passage / 수식 넣기 → 이 문단의 수식**에서 고르거나 **Common notation / 자주 쓰는 표기**를 고쳐 쓴다. 직접 입력한 `$…$` 또는 `$$…$$`는 **Math preview / 수식 미리보기**에서 확인한다.

- **공개 사이트 안에서 바로 제출(기본):** 공개 GitHub Pages 게시본에서는 GitHub 계정이 없어도 작성 창의 공개 안내에 동의한 뒤 바로 제출할 수 있다. 공유 접수 Worker(`pl-reader-intake`)가 Cloudflare Turnstile 확인 뒤 전용 접수 봇(`maokami-pl-reader-intake[bot]`) 명의로 이 저장소의 공개 `textbook feedback` Issue를 생성한다([사이트 접수 운영](reader-intake.ko.md)). 표기할 이름(Credit)은 선택 사항이다. 제출 직후 같은 문단에 접수 영수증이 표시되며, 네트워크가 끊겨 결과가 불명확하면 작성 창의 **이 접수 다시 확인**으로 같은 접수를 중복 생성 없이 조회할 수 있다.
- **GitHub에서 직접 열기:** 저장소가 공개되어 있으므로 누구나 GitHub 계정으로 로그인해 질문 양식(`question.md`), 정정 양식(`correction.md`), 또는 [GitHub Discussions Q&A](https://github.com/Maokami/lean4-dependent-types/discussions/categories/q-a)에 직접 글을 남길 수 있다. 직접 Issue를 열 때 본문에 `Chapter: 06`(또는 `Session: 06`)처럼 장 번호를 적어 두면 제목을 편집해도 해당 장의 기록으로 연결된다.

## 기여의 라이선스

기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다. 작성 창의 제출 버튼 위, PR 양식, 질문·정정 Issue 양식에도 같은 문구가 있다. 자세한 구분은 저장소 README의 「기여와 라이선스」 절에 있다.

## 공개 질문 카드와 의견 처리 상태 확인

- **문단 옆 질문 카드와 이 장의 공개 질문:** 접수·검토된 독자 질문과 답변은 서드파티 댓글 위젯(giscus) 없이 빌드 시점에 문단 옆 4상태 카드(**검토 중** · **답변 완료** · **본문 반영됨** · **완료됨**)와 장 하단 **Public questions in this chapter / 이 장의 공개 질문** 목록으로 렌더링된다. 로그인 없이 바로 읽을 수 있다.
- **Feedback and chapter history / 의견과 원고 이력:** 장 끝에서 펼치면 반영된 정정 요약, 이 장의 질문과 의견 전체(공개 GitHub Issues 검색), 검토 결과(`reader proposal` PR), 해당 리비전의 Lean 원고 및 변경 이력 링크를 확인할 수 있다. 정정 제안은 관리자가 PR을 검토·승인해 병합하고 Pages 게시 검증이 끝나면 본문에 반영되며, 원래 Issue의 봇 상태 댓글이 제안·승인·거부·게시 단계에 맞춰 갱신된다. [정정 검토 안내](feedback-maintenance.ko.md)
