# Lean 4 실습집 · 명세에서 증명까지

**첫날 할 일**은 출고 규칙을 자연어에서 Lean의 명제로 옮기고 같은 결론을 증명 항과 전술로 각각 만드는 것이다. 6장에서는 범위 검사기를 구현하고 반환값과 실패 경계의 정확성을 증명한다.

[1장 바로 읽기](docs/first.md) · [답 없는 첫 실습 파일](docs/start/FirstProof.lean) · [장별 선독·실습·채점·상태](docs/curriculum.md) · [네 원서의 역할과 이용 조건](docs/sources.md)

[elan](https://lean-lang.org/install/)과 Python 3을 설치한 뒤 저장소 루트에서 실행한다.

```sh
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
lean --version
cp docs/start/FirstProof.lean Trial.lean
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

Actions의 Workbook checks가 고정 Lean으로 결정적 검사를 실행한다. Textbook pilot은 수동 또는 월요일 01:37 UTC에 GitHub 호스트에서 실행되어 6장 명세와 시작 파일을 검토한다. textbook-pilot/report.json에 모델·판본·SHA·입력 발췌·실제 응답을 저장한다. 제안의 채택 여부는 해당 SHA의 Lean 실행 결과와 대조한다.
