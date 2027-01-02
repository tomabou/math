import NR53.RepairTick

/-! The one-source movement computes the transformation witnessed by the chain of events. The endpoint price, terminal vector and all trial columns come from this walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}

def Tracks (z z' : Cabinet F) (D G : Matrix (Fin n) (Fin n) F) :=
  ∀ k, k < z.1.2.1 → ∀ v : Fin n → F,
    trialRow n z.1 k = D *ᵥ v → trialRow n z'.1 k = G *ᵥ v

/-! One local chain with its repaired children. The preconditions describe only the input, including the masked table, never an output property of the run. -/
section
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}

structure Launch (s : Fin n) (P d : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F)
    (f : V → Fin n → F) (D : Matrix (Fin n) (Fin n) F)
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n)) : Prop where
  ready : Stacked A z P₀
  split : Internal d D
  price : Carries P (evalAt n z.1.1.1.2) D
  unit : IsUnit D
  block : ∀ i j, A.ofAxis i = A.ofAxis j → d i = d j
  outside : ∀ i j, A.ofAxis i ≠ A.ofAxis j → B.B i j = transport D (adjusted s d K f) i j
  source : B.c = D *ᵥ center s f
  start : z.1.1.2.1 = -P s
  limit : ∀ i, d i ≤ (leftTime z : ℤ)

theorem Launch.frame (v : Launch s P d K f D A z P₀) :
    Frame d P (P s) (adjusted s d K f) (center s f) A z 0 D :=
  ⟨.zero v.split v.price v.unit,fun i j a _ => v.block i j a,
    fun i j h _ => v.outside _ _ (mt (v.block i j) h),v.source,by simpa using v.start⟩

end

end NR53.Repair
