import Products
namespace Core

inductive Red : E → E → Prop where
  | beta : Red (.app (.lam b) a) (instantiate b a)
  | delta : Red (.name 0) (.univ 0)
  | fn : Red f g → Red (.app f a) (.app g a)

inductive Path : E → E → Prop where
  | refl : Path t t
  | cons : Red t u → Path u v → Path t v

theorem aliasBeta : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  skip

theorem opaqueName {u} : ¬ Red (.name 1) u := by
  skip

theorem changeType (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := by
  skip

theorem syntaxDiffers : E.name 0 ≠ E.univ 0 := by
  skip

-- 확인 문제 · 함수 적용식과 univ 0이 합류할 때 오른쪽에서도 축약이 필요한가?
theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  skip

end Core
