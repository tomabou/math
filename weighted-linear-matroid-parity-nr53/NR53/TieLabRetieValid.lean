import NR53.TieLabRetieLicensed
import NR53.PageSparseBare

/-! Local validity of the packet supplied to the sparse postorder program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

def lit (n a : ℕ) := tab false n fun i => decide (i < a)

theorem lit_bits (n a : ℕ) : Bands.colors n (lit n a) = rowBits n a :=
  funext fun i => tab_in false (fun j => decide (j < a)) i.isLt

theorem valid (z : Footprint r κ β (Recording.label τ) π p (tones n a) J C M)
    (u : a ≤ n) (cost : ∀ i, π i = fees i.val)
    (v : Twins (Recording.label τ) (tones n a))
    (c : Bands.Compact n (lit n a) κ) (h : Reduce.Peel.Padded n κ) :
    Postorder.Split.Pages.ValidInput (lit n a) (job n κ fees) [] := by
  refine ⟨?_,?_,h⟩
  · have x := licensed z u cost v
    unfold Postorder.Split.Pages.sides
    change Restart.Licensed _ _ (Branched.signs (Bands.colors n (lit n a))) []
    rw [lit_bits]
    exact x
  obtain ⟨s,xs,b,l,t⟩ := c
  exact ⟨s,xs,b,l,t⟩

end NR53.Repair.Actual.Retie
