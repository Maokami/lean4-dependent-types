# Lean 4 실습집 · 명세에서 증명까지

**첫날 할 일**은 출고 규칙을 자연어에서 Lean의 명제로 옮기고 같은 결론을 증명 항과 전술로 각각 만드는 것이다. 6장에서는 범위 검사기를 구현하고 반환값과 실패 경계의 정확성을 증명한다.

[1장 바로 읽기](docs/first.md) · [답 없는 첫 실습 파일](docs/start/FirstProof.lean) · [장별 선독·실습·채점·상태](docs/curriculum.md) · [네 원서의 역할과 이용 조건](docs/sources.md)

[elan](https://lean-lang.org/install/)과 Python 3을 설치한 뒤 저장소 루트에서 실행한다.

```sh
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
lean --version
cp -n docs/start/FirstProof.lean Trial.lean
lean Trial.lean
```

미작성 명제에서 발생하는 첫 오류를 확인하고 1장에 따라 Trial.lean을 채운다. `python3 tools/grade.py FirstProof Trial.lean`이 통과하면 다음 장으로 간다.

## 교재 검증

```sh
python3 tools/check.py
python3 -m pip install -r requirements.txt
python3 -m mkdocs build --strict
python3 tools/check_links.py
python3 .github/check_template_drift.py --root . --strict
```

Python 3.12에서 검증한다. 로컬 렌더 진입점은 site/index.html이다. Maokami/textbook-template v0.3.0 (811685c426c3a4a67bc15d398c2fcdae9c91ffc4)의 release.py init과 static-pages 프로필에서 생성한 관리 파일을 사용한다. 비공개 저장소에서 실습을 검증하며 외부 게시 워크플로는 없다.

Actions의 Workbook checks가 고정 Lean으로 결정적 검사를 실행한다. Textbook pilot은 수동 또는 월요일 01:37 UTC에 GitHub 호스트에서 실행되어 예약 실행에서는 6장을, 수동 실행에서는 선택한 장의 명세와 시작 파일을 검토한다. textbook-pilot/report.json에 모델·판본·SHA·입력 발췌·실제 응답을 저장한다. 제안의 채택 여부는 해당 SHA의 Lean 실행 결과와 대조한다.

## 객체언어와 의존 타입 이론 · 7–20장

6장까지 사용한 Lean을 이제 작은 언어의 문법과 규칙을 기술하는 메타언어로 쓴다. 7–12장은 평가·치환·타입 안전성과 주석 있는 검사, 13–18장은 값 도달·다형성·의존 곱과 우주, 19–20장은 작은 코어의 검사와 건전성으로 이어진다. [장별 예와 증명 계약, 구현 상태](docs/curriculum.md#object)

주교재는 Mimram의 *Program = Proof* 2026-12-03 편집본이다. 객체언어의 평가와 논리관계는 Pierce의 *Types and Programming Languages* (MIT Press, 2002), 의존 규칙은 Nederpelt와 Geuvers의 *Type Theory and Formal Proof: An Introduction* (Cambridge, 2014)과 대조한다. 앞 과정에서 인용한 Thompson의 *Type Theory and Functional Programming*은 별도 저서다.

7–20장에는 본문·시작 파일·힌트·기준 답안과 장별 채점 계약이 있다. [7장 조건 신호](docs/signals.md)에서 두 걸음의 유도를 만든 뒤 [12장 타입 추론](docs/inference.md), [18장 우주 분리](docs/universes.md), [20장 검사 건전성](docs/soundness.md)에서 각 묶음의 정리를 검산한다. 20장의 성공 결과는 적형 문맥과 선언적 타입 유도를 보장한다. 제한된 변환 검사의 불일치와 연료 소진에는 일반적인 유도 불가능성 보장을 붙이지 않는다.

19장 풀이를 20장에서 이어 쓸 때는 두 사본을 같은 디렉터리에 두고 `python3 tools/grade.py Soundness TrialSoundness.lean --checker TrialChecker.lean`을 실행한다. 이 명령은 제출한 Checker를 채점한 뒤 같은 모듈에서 Soundness를 검사한다.

### 한국어 원고 재검토

Actions의 **Textbook pilot → Run workflow**에서 원고 PR 번호와 장을 고른다. 실행은 그 PR의 현재 head에서 본문·힌트·풀이·Lean 선언을 읽는다. 예약 실행은 월요일 UTC 01:37에 아직 검토할 장을 하나 고른다. 모델은 hosted CPU에서 고정 판본으로 실행된다. 한 실행은 한 장, UTC 하루 두 실행까지이며 재실행은 모델을 호출하지 않는다. 빈 대기열도 보고서에 표시된다.

실행의 `textbook-pilot-…` artifact에 있는 `report.json`을 연다. `code_review`는 같은 PR head에 달린 Codex 앱의 코드 리뷰 상태이며, `response`는 장별 모델의 편집 제안이다. 제안의 인용과 선언을 `evidence`에서 대조한다. 근거가 맞으면 **같은 원고 PR**에서 해당 문장과 필요한 힌트·풀이를 고치고, 검토한 입력 지문을 `tools/editorial_decisions.json`에 남긴다. 예를 들면 지문을 키로, `{"decision":"유지","reason":"검사기의 성공 전제가 본문에 명시돼 있다","pr":49}`를 값으로 기록한다. 적용·기각을 기록한 입력은 이후에도 생략한다. 진행 중인 검토의 중복은 artifact 이력으로 거른다.

모델이나 러너 대기 중에도 편집자는 PR의 Files changed에서 문제 문장과 같은 장의 Lean 선언을 열어 대조하고 기존 PR을 보완할 수 있다. 새 판본에서 다시 확인하려면 원고 변경을 push한 뒤 같은 PR 번호로 실행한다.
문단을 교정할 때 기존 이슈의 처리 이력을 유지하려면 새 문단 ID에서 기존 ID로의 대응을 `tools/paragraph_aliases.json`의 해당 페이지에 기록한다. 예를 들어 7장 풀이에서는 두 test 유도의 설명을 고친 뒤에도 이전 문단 주소와 질문 이력을 사용한다. 로컬 수정본이나 원격에서 확인할 수 없는 커밋에는 원고 접수 버튼이 표시되지 않는다.

모델 단계는 저장소 읽기 권한으로 실행한다. 별도 기록 단계는 교정 이슈 #45에 프로토콜·입력 지문·자동 판정만 남겨 artifact가 만료된 뒤에도 같은 입력을 건너뛴다. 주차에 따라 시작 장을 바꾸며, 원고 PR의 기각·유지 기록도 조회한다. 수동 재시험은 근거 추출·판정 프로토콜이 달라졌을 때 하루 상한 안에서 가능하다. 모델 실행 성공, 형식·언어 검사, 편집자의 의미 대조와 채택은 별도로 확인한다.
