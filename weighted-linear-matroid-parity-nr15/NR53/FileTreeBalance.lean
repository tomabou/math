import NR53.FileTreeRecords

/-! All the work of choosing a plan and executing it can be charged to the same insertion. The reserve is solely an amortized analysis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c f g h i j k m n r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}
variable {D E W : Finset ℕ}

def volume (H : ℕ) (P : Plan) := H+1+bill P
def prepay (H : ℕ) (S : Finset ℕ) := 2*reserve H S*(3*(H+1))
def perInsert (H : ℕ) := 32*(H+1)^2

theorem Plan.Valid.volume_le (p : P.Valid H S a h) :
    volume H P + prepay H (refile S a h) ≤ perInsert H + prepay H S := by
  have z := p.bill_bound
  obtain ⟨_,_,l,m,_⟩ := p
  have q := Nat.mul_le_mul_right (3*(H+1)) (m.debit l)
  unfold volume prepay perInsert
  nlinarith only [z,q,Nat.zero_le H,Nat.zero_le (H*H)]

theorem volume_budget (r : I → ℕ) (p : I → Plan) :
    Budget (fun i => (volume (r i) (p i):ℝ)) := by
  intro i
  simp [volume]
  linarith [Nat.cast_nonneg (α:=ℝ) (r i),Nat.cast_nonneg (α:=ℝ) (bill (p i))]

theorem volume_ge (H : ℕ) (p : Plan) : (H:ℝ) ≤ volume H p :=
  Nat.cast_le.mpr (by unfold volume;omega)

theorem volume_bill (H : ℕ) (p : Plan) : (bill p:ℝ) ≤ volume H p :=
  Nat.cast_le.mpr (Nat.le_add_left ..)

end NR53.OrderTree
