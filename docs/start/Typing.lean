import Binding
namespace Workbook

abbrev Ctx := List Ty

inductive HasType : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → HasType Γ (.var i) A
  | lit : HasType Γ (.lit b) .bit
  | gate : HasType Γ c .bit → HasType Γ y A → HasType Γ n A → HasType Γ (.gate c y n) A
  | lam : HasType (A :: Γ) b B → HasType Γ (.lam A b) (.arr A B)
  | app : HasType Γ f (.arr A B) → HasType Γ a A → HasType Γ (.app f a) B

theorem bitId : HasType [] (.lam .bit (.var 0)) (.arr .bit .bit) := by
  skip

theorem emptyVar {A} : ¬ HasType [] (.var 0) A := by
  skip

theorem app_inv (h : HasType Γ (.app f a) B) :
    ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := by
  skip

-- 확인 문제 · 객체언어 항 (λx:bit.x) true의 타입을 유도할 때 HasType.app의 두 전제는 무엇인가?
theorem applyBitId : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit := by
  skip

end Workbook
