# 접수 기록 풀이

record에서 mark와 channel을 꺼낸다. channel이 바코드면 stamp code가 서명이고, 서명이면 받은 signature를 쓴다. 두 경우 모두 mark를 보존해 결론을 만든다. 바코드 가지만 남기면 서명 증명을 받은 가지의 목표가 남는다. 그 가지에서는 바코드를 가정할 수 없다. [완성 파일](Cases.lean) · [다음 장](../equal.md)

## 확인 문제 복기

서명으로 접수한 기록에서도 바코드 증빙이 필요한가?

오른쪽 가지에는 이미 서명이 있다. 결과의 첫 성분은 봉인이고 두 번째가 서명이므로 두 성분의 타입을 대조한다.

```lean
theorem signedReceipt (s : Seal) (sig : Signed) (stamp : Barcode → Signed) : Signed :=
  (acceptRecord (record := ⟨s, Or.inr sig⟩) (stamp := stamp)).2
```
