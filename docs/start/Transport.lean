import Typing
namespace Workbook

abbrev RenOK (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A

theorem liftRenOK (h : RenOK Γ Δ ρ) : RenOK (B :: Γ) (B :: Δ) (liftRen ρ) := by
  intro i A look
  cases i with
  | zero => exact look
  | succ i => exact h look

theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) : HasType Δ (rename ρ e) A := by
  skip

theorem weaken (t : HasType Γ e A) : HasType (B :: Γ) (rename Nat.succ e) A := by
  skip

abbrev SubOK (Γ Δ : Ctx) (σ : Nat → Tm) :=
  ∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A

theorem liftSubOK (h : SubOK Γ Δ σ) : SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  skip

theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) : HasType Δ (subst σ e) A := by
  skip

theorem betaType (body : HasType (A :: Γ) b B) (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  skip

-- 확인 문제 · bit 하나인 문맥 앞에 함수 타입을 넣으면 원래 변수의 인덱스는 얼마인가?
theorem weakenBit : HasType [.arr .bit .bit, .bit] (.var 1) .bit := by
  skip

end Workbook
