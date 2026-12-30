# 만들며 배우는 의존 타입 · Verso 원고

[교재 첫 화면](site/html-multi/index.html) · [한국어판 번역 절차](../docs/korean-translation.ko.md) · [독자 안내](../docs/reader-guide.ko.md)

영어 장 원고는 `DTBook/Ch01.lean`부터 `DTBook/Ch11.lean`까지, 한국어 원고는 `DTBook/Translations/`의 같은 이름 파일이다. 장마다 데모 `DTBook/Demo/ChNN.lean`(2–11장)과 연습·과제·해답 시트 `DTBook/Sheets/ChNN/`가 있고, 공유 언어는 `DTBook/Lang/`에 있다. [루트 문서](DTBook.lean)가 서문과 장·부록의 순서를 정하고, [한국어판 루트](DTBook/Korean.lean)가 한국어 원고 전체를 같은 순서로 묶는다. 절 태그 `chNN-v2-sK`는 `chapter-NN/index.html` 안에서 해당 절을 가리킨다. `v2`는 1판 절·문단 주소(`chNN-sK…`)와 겹치지 않게 하는 판 표시다. 부 구분(1–3, 4–7, 8–9, 10–11장)은 [editions.py](editions.py)의 `PARTS`가 두 판의 차례에 적용한다.

| 원고 | 내용 |
|---|---|
| [Glossary](DTBook/Glossary.lean) | 부별 용어, 한국어 대응어, 이 책에서의 뜻과 첫 사용 위치. [근거와 금지 변형](term-evidence.json) |
| [Sources and Licences](DTBook/Sources.lean) | 원서 판본, 쪽 링크, 이용 조건 |
| [Disclosure](DTBook/Disclosure.lean) | 힌트와 접힌 증명에 쓰는 `:::disclosure` 지시문 |

## 빌드

Lean과 Verso 버전은 [lean-toolchain](lean-toolchain)과 [lake-manifest.json](lake-manifest.json)에 고정했다. 이 디렉터리에서 실행한다.

```sh
lake build +DTBook.Ch03 +DTBook.Translations.Ch03
python3 sheets.py --check
python3 workbook.py --check
python3 axiom_audit.py
python3 build_site.py
python3 check_study.py
```

첫 명령은 3장의 두 판과 그 장이 가져오는 Lean 증명을 검사한다. `sheets.py --check`는 장마다 연습·과제·해답 시트를 독립 파일로 만들어 `lean`으로 검사하고(연습·과제는 `sorry` 허용, 해답은 `sorry` 불허), 시트와 해답의 선언 머리가 같은지, 한국어 시트의 Lean 코드가 영어와 같은지 확인한다. `workbook.py --check`는 같은 시트 검사를 모든 장에 대해 돌린다. `build_site.py`는 두 판을 렌더링하고 `site/html-multi/index.html`(영어)과 `site/html-multi/ko/index.html`(한국어)을 만든다. 일부 장만 빌드했을 때는 `python3 build_site.py --partial`로 있는 장만 미리 볼 수 있다. `check_study.py`는 독자 도구, 시트 패널, 두 판의 문단 주소 일치, 1판 주소 처리(1–9장에 1판 절·문단 ID가 없고 10–21장에 안내 쪽이 있는지)를 검사한다. `python3 axiom_audit.py`는 영·한 장 모듈이 내보내는 모든 정의와 풀이가 표준 공리(propext, Classical.choice, Quot.sound)만 쓰는지 확인하고, `--mutation-test`는 풀이를 `sorry`로 바꾼 사본이 실제로 거절되는지 확인한다.

독립 시트는 시트가 가져오는 공유 언어(`DTBook.Lang.*`)와 데모(`DTBook.Demo.*`) 모듈을 의존 순서대로 펼쳐 넣고 import 없이 검사되게 만든 파일이다. 사이트는 이 파일을 `lean/chapter-NN-exercise.lean`, `-homework.lean`, `-solutions.lean`(한국어판은 `lean/ko/…`)으로 내보내고, 장 본문 아래의 **Exercises and homework / 연습과 과제** 패널이 세 파일을 내려받게 한다. 각 파일은 `SPDX-License-Identifier: Apache-2.0` 머리 주석으로 시작한다.

전체 한국어판만 따로 확인하려면 `lake build textbook-ko && .lake/build/bin/textbook-ko --output /tmp/ko`를 실행한다. 게시용 한국어 페이지는 `build_site.py`가 지문이 최신인 장만 골라 영어판과 같은 문단 주소로 만든다.

## Codespaces

기본 Learner 구성은 `learn/DTBook/Sheets/Ch01/Exercise.lean`을 열고 `learn/`에서 두 판의 시트와 필요한 Lean 모듈을 빌드한다. 한국어 시트는 같은 프로젝트의 `DTBook/Translations/Sheets/`에 있다. `learn/DTBook`은 원고와 실습의 공통 Lean 소스에 연결되므로 어느 경로에서 시트를 열어도 같은 파일을 편집한다.

원고를 빌드할 때는 Codespace를 만들면서 Author 구성을 고른다. 이 구성은 `verso/DTBook.lean`을 열고 `verso/`에서 기존 원고 빌드를 실행한다. Lean 도구 체인은 두 구성에서 공유한다. Verso 의존성을 갱신할 때는 `verso/`와 `learn/`의 Lake 설정 및 잠금 파일을 함께 갱신한다.

## 관리자 설정

- **Pages 배포.** `.github/workflows/pages.yml`(Publish textbook)은 `main`에 push될 때마다 사이트를 빌드·검사하고 Pages artifact를 올린다. 배포는 저장소 변수 `PAGES_ENABLED`가 `true`일 때만 실행한다. **Settings → Pages → Build and deployment → Source: GitHub Actions**를 켠 뒤 **Settings → Secrets and variables → Actions → Variables**에 `PAGES_ENABLED=true`를 추가한다. 게시 주소가 `https://maokami.github.io/lean4-dependent-types/`가 아니면 `BOOK_SITE_URL`에 끝의 `/`까지 포함한 주소를 넣는다. 문단 링크 복사와 이슈 본문의 문단 주소가 이 값을 쓴다.
- **교재 안 의견 접수.** 질문·정정 작성 창은 기본적으로 GitHub 이슈 작성 화면으로 넘긴다. 변수 `READER_INTAKE_ENDPOINT`(`https://<이름>.<계정>.workers.dev/submit` 형식의 Worker 주소)와 `READER_INTAKE_SITEKEY`(Cloudflare Turnstile 사이트 키)를 **둘 다** 설정한 빌드에서만 교재 안 제출 양식이 켜진다. 하나라도 없으면 양식은 비활성 상태로 남는다. Worker와 Turnstile 위젯은 PL 교재의 `pl-reader-intake`를 공유한다(새로 만들지 않는다). 작성 창은 요청에 `book: 'lean4-dependent-types'`와 `chapter`를 보내며, Worker의 `BOOKS`에 이 교재가 있어야 받는다. 공유 접수 App `maokami-pl-reader-intake`가 이 저장소의 Issues 쓰기 권한을 가져야 한다. 설정은 `docs/repository-setup.ko.md`.
- **공개 질문 카드와 최근 의견 목록.** 구형 giscus 장 토론은 은퇴했으며, 공개 질문·답변은 빌드 시점에 `review_index.py`와 `static/reader.js`가 문단 옆 4상태 카드와 장 하단 공개 질문 목록으로 렌더링한다. 장 끝 **의견과 원고 이력**의 최근 의견 피드는 공개 저장소에서 `BOOK_REPO_PUBLIC=true`(워크플로 자동 전달)일 때 켜지며, 로컬 미리보기에서는 검색 링크만 표시할 수 있다. 자세한 운영 안내는 `docs/feedback-maintenance.ko.md`의 「공개 질문 카드와 Discussions」 절에 있다.
