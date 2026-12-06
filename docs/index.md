# Lean 4 실습집 · 명세에서 증명까지

스캔한 소포를 출고할 수 있다는 말을 Lean 함수의 타입으로 적고 그 타입에 맞는 증명 항을 만들자. 마지막에는 외부에서 입력받은 번호를 검사해 도장을 읽는 프로그램을 작성한다. 범위 안의 입력은 반드시 성공하는지, 성공한 위치가 요청 번호와 같은지, 어느 때 실패하는지를 모든 입력에 대해 증명한다.

[1장 본문](first.md) · [첫 시작 파일](start/FirstProof.lean) · [여섯 장 과정표](curriculum.md) · [원서 읽기와 이용 조건](sources.md)

[elan 설치 안내](https://lean-lang.org/install/)에 따라 elan을 준비하고 체크아웃 루트에서 실행한다. 별도 Lean 라이브러리는 필요 없다.

```sh
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
lean --version
cp docs/start/FirstProof.lean Trial.lean
lean Trial.lean
```

마지막 명령은 첫 번째 미완성 명제에서 오류를 낸다. [1장](first.md)의 명세를 읽고 Trial.lean을 채운 뒤 `python3 tools/grade.py FirstProof Trial.lean`으로 확인한다.
