import NR15.Tier.SwDetect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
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

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

open Spin.Deferred
variable {h g : Fin n → F} {e : Ext F (Fin n → F)}
local notation "dt" => dotProductEquiv F (Fin n)

variable {f : Ext F (Fin n → F)} {w t : ℤ}

theorem axis_test (p σ : Fin n → ℤ) (i : Fin n) :
    TestRow p σ (-(p i)) (-(σ i)) (axis F i) := by
  intro j h
  have : j = i := by by_contra q;simp [axis,q] at h
  subst j;simp

theorem sample_side (h : Exposure p (tones n a) w t e f)
    (u : sample2 (axis F s) v e ≠ 0) : -2 ≤ t := by
  let x := cut (dt (axis F s)) e
  have z : dt v (firstVec x) ≠ 0 := by rw [eval_first];exact u
  have y : ∃ i, firstVec x i ≠ 0 := by
    by_contra! q
    exact z (by rw [show firstVec x = 0 from funext q,map_zero])
  obtain ⟨i,r⟩ := y
  have b : vac (cut (dt (axis F i)) x) ≠ 0 := by
    rw [← eval_first,dotProductEquiv_apply_apply,axis_dot]; exact r
  have g := ((h.cut_pair (axis_test p _ s).priced).cut_pair (axis_test p _ i).priced).scalar.1 b
  have l (j : Fin n) : -1 ≤ tones n a j := by
    unfold tones Branched.signs;split <;> omega
  have := l i
  have := l s
  omega

theorem sample_axis (q : i ≠ s) :
    sample2 (axis F s) v (basisElt F i * basisElt F s) = -(v i) := by
  change vac (cut (dt v) (cut (dt (axis F s)) _)) = _
  rw [basisElt,basisElt,cut_gen,CliffordAlgebra.contractLeft_ι,dotProductEquiv_apply_apply,
    dotProductEquiv_apply_apply,dot_axis,dot_axis]
  simp [axis,q,CliffordAlgebra.contractLeft_ι,dot_axis,dotProductEquiv_apply_apply]

end NR15.Radius
