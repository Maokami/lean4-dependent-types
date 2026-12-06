# 묶음 세기 풀이

빈 묶음을 앞에 붙인 결과는 ys이고 0 + labels ys는 labels ys와 같다. cons 가지에서 왼쪽은 (labels (tail ++ ys)).succ다. 꼬리의 귀납가설로 안쪽을 labels tail + labels ys로 바꾸면 Nat.succ_add로 정리한 오른쪽과 일치한다. 모든 목록에서 0을 반환해도 합 정리 하나는 성립한다. 비어 있지 않은 표본의 개수를 검사하는 이유다. [완성 파일](Induction.lean) · [다음 장](../slots.md)
