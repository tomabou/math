import NR15.Tier.WtTrack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000
open NR15.Radius
variable {f' : Fin n → F} {r : (Fin n → F) → F} {w : Fin n}
variable [NeZero n]


def screen (L : Set (Fin n)) (f : Fin n → F) (i : Fin n) := if i ∈ L then f i else 0

def Sealed (u : Route F n Y) (k : ℕ) (L : Set (Fin n)) :=
  ∀ i j, u.owner k i = u.owner k j → i ∈ L → j ∈ L

theorem basis_next (h : Row u color k) (z : Fin n → F) (i : Fin n) :
    u.basis (k+1) z i = u.basis k z i + if i = u.top k then u.col k ⬝ᵥ u.basis k z else 0 := by
  rw [h.move,LinearMap.comp_apply,Matrix.toLin'_apply,changeAt,Matrix.transpose_add,
    Matrix.transpose_one,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
  congr 1
  change _ ⬝ᵥ _ = _
  by_cases t : i = u.top k
  · rw [ite_eq_left t]
    apply congrArg (fun x => x ⬝ᵥ u.basis k z)
    ext j
    simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]
  rw [ite_eq_right t]
  exact Finset.sum_eq_zero fun j _ => by simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]

theorem Sealed.before (s : Sealed u m L) (h : RunsTo u color m) (a : k ≤ m) :
    Sealed u k L := fun _ _ y => s _ _ (join_after h a le_rfl y)

theorem Sealed.layer (s : Sealed u m L) (h : RunsTo u color m) (a : k < m)
    (b : i ∈ u.zone k) (c : j ∈ u.zone k) :
    i ∈ L ↔ j ∈ L := by
  have t := ((h _ a).join _ _).mpr (.inr ⟨b,c⟩)
  have x := s.before h (show k+1 ≤ m from a)
  exact ⟨x _ _ t,x _ _ t.symm⟩

theorem Sealed.view (s : Sealed u k L) (h : RunsTo u color m)
    (a : k ≤ m) (d : u.basis 0 = LinearMap.id) (z : Fin n → F) :
    u.basis k (screen L z) = screen L (u.basis k z) := by
  induction k with
  | zero => rw [d];rfl
  | succ k ih =>
    have t : RunsTo u color (k+1) := fun i p => h i (p.trans_le a)
    have b := h k a
    have q := ih (s.before t (Nat.le_succ _)) (Nat.le_of_succ_le a)
    funext i
    rw [basis_next b,q,screen,screen,basis_next b]
    by_cases e : i = u.top k
    · rw [ite_eq_left e,ite_eq_left e]
      have l (j) (w : u.col k j ≠ 0) : j ∈ L ↔ i ∈ L :=
        s.layer t (Nat.lt_succ_self k) (b.support _ w).1 (e.symm ▸ b.held)
      by_cases y : i ∈ L
      · rw [ite_eq_left y,ite_eq_left y,add_right_inj]
        apply sum_congr rfl
        intro j _
        by_cases x : u.col k j = 0
        · rw [x,zero_mul,zero_mul]
        rw [screen,ite_eq_left ((l _ x).mpr y)]
      rw [ite_eq_right y,ite_eq_right y,zero_add]
      apply sum_eq_zero
      intro j _
      by_cases x : u.col k j = 0
      · rw [x,zero_mul]
      rw [screen,ite_eq_right (mt (l _ x).mp y),mul_zero]
    simp only [ite_eq_right e,add_zero]

end NR15.Vote
