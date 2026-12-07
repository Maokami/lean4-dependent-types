# 10. 약화와 치환

**시작 파일을 열기 전에** 문맥 맨 앞에 바인딩을 추가한 뒤 기존 변수의 타입을 추적한다. bit 하나인 문맥 앞에 함수 타입을 넣으면 원래 변수의 인덱스는 얼마인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/16)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

9장의 HasType에서 같은 유도를 더 큰 문맥으로 옮긴다. P §4.1.5와 N §2.10에서 문맥 변경의 전제를 읽는다. [판본과 절](curriculum.md#object)

`weaken`의 전제는 `HasType Γ e A`이고 결론은 `HasType (B :: Γ) (rename Nat.succ e) A`다. 자유 변수의 번호를 옮겨 같은 바인딩을 가리키게 한다. 람다 안에서는 그 람다가 묶은 0번을 그대로 둔다.

## 손으로 따라가기

[bit]에서 #0 : bit다. 앞에 bit → bit를 추가하면 [bit → bit, bit]가 된다. 원래 0번 변수를 새 문맥에서 가리키는 항은 #1이다. 그 타입은 여전히 bit다. #0을 그대로 두면 함수 타입을 읽게 된다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Transport
export LEAN_PATH="$PWD/.workbook/Transport"
cp -n docs/start/Transport.lean TrialTransport.lean
lean TrialTransport.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Transport.lean)로 진행한다. renames에서는 원래 조회를 목적 문맥의 조회로 보내는 RenOK를 쓴다. weaken을 얻은 뒤 liftSubOK의 후속자 가지에 적용한다. substitutes에 타입 보존 치환을 주고 마지막에는 plug 한 칸에 특수화하여 betaType을 만든다.

저장소 루트에서 `python3 tools/grade.py Transport TrialTransport.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

plug true로 [bit]의 #0을 빈 문맥으로 옮길 때 필요한 유도는 무엇인가?

11장의 β 걸음에서 betaType을 호출한다. [단서](hints/transport.md) · [변형 문제 풀이](solutions/transport.md)

## 확인 문제 채점과 복기

작업본 끝의 `weakenBit` 정리를 완성한다. `python3 tools/grade.py Transport TrialTransport.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/transport.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
