# 20장 풀이

context의 성공 값은 PLift (WF Path Γ)다. 그 down 필드와 synth 성공 값의 property를 짝지으면 `inferSound`의 결론이 된다. `checkSound`의 가운데 증인은 classify가 계산한 레벨이다. 오류 가지에선 공개 성공 응답을 만들 경로가 없어 증거를 합성할 필요가 없다.

`familyUse`를 계산할 때 f의 Π 바깥 인자 X를 안쪽 Π 아래로 보낸다. lift가 X를 한 칸 올리는 덕분에 #1이 남는다. 변환 불일치 증명에서는 name0의 유일한 다음 항 U0과 오른쪽 U1을 대조한다. 한도 부족은 이런 불가능성의 논증을 제공하지 않는다. [전체 Lean 답안](Soundness.lean)

## 확인 문제 복기

`checkSound`의 결론에서 문맥의 적합성과 기대 타입의 분류 증거를 지나면 무엇이 남는가?

첫 성분은 문맥 적합성이다. 둘째 성분의 첫째는 기대 타입이 어떤 우주에 속한다는 존재 증명이고 마지막 성분이 항 t의 유도다. 오류 응답에는 성공 등식 h를 만들 수 없다.

```lean
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A :=
  (checkSound h).2.2
```
