# 라벨 풀이

수 2에 대한 식은 정의를 펼치면 3으로 계산된다. 변수 old와 fresh를 넣은 두 식은 h가 문맥에 있어도 각각 다른 변수에 붙은 successor로 남는다. rw [h]를 수행한 뒤에는 양쪽이 `afterLabel` fresh가 되어 끝난다. [완성 파일](Equal.lean) · [다음 장](../induction.md)

## 확인 문제 복기

입력이 변수일 때 계산만으로 두 결과가 같아지는가?

안쪽 적용의 등식을 먼저 얻으면 그 등식이 바깥 적용의 입력이 된다. 서로 독립인 i와 j 사이에는 h가 필요하다.

```lean
theorem sameLabelTwice (i j : Nat) (h : i = j) : afterLabel (afterLabel i) = afterLabel (afterLabel j) :=
  sameLabel _ _ (sameLabel _ _ h)
```
