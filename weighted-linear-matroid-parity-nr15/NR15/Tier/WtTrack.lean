import NR15.Tier.WtGuard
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
variable [NeZero n]
variable {f' : Fin n → F} {r : (Fin n → F) → F} {w : Fin n}


def Track (u : Route F n Y) (k : ℕ) (f : Fin n → F) (r : (Fin n → F) → F) :=
  ∀ z, f ⬝ᵥ u.basis k z = r z

theorem Track.prev (t : Track u (k+1) f r) (h : Row u color k) :
    Track u k (changeAt (u.top k) (u.col k) *ᵥ f) r := by
  intro z
  rw [← t z,h.move,LinearMap.comp_apply,Matrix.toLin'_apply,dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

theorem retreat (q : RunsTo u color m) (a : k ≤ m)
    (z : Track u m f r) (g : ∀ i, f i ≠ 0 → c ≤ u.price m i) :
    ∃ f', Track u k f' r ∧ Guard u m k f' c := by
  induction a using Nat.decreasingInduction with
  | self =>
    exact ⟨f,z,fun i y => by simpa [crown] using g _ y⟩
  | of_succ k h ih =>
    obtain ⟨w,t,e⟩ := ih
    exact ⟨_,t.prev (q k h),guard_previous q h e⟩

theorem change_inj {x y : Fin n → F} (u : f i = 0)
    (e : changeAt i f *ᵥ x = changeAt i f *ᵥ y) : x = y := by
  have h := congrFun e i
  rw [change_vector,change_vector,u,zero_mul,zero_mul,add_zero,add_zero] at h
  funext j
  have t := congrFun e j
  rwa [change_vector,change_vector,h,add_left_inj] at t

theorem Track.unique (s : u.basis 0 = LinearMap.id) (q : RunsTo u color m)
    (d : k ≤ m) (a : Track u k f r) (b : Track u k f' r) : f = f' := by
  induction k generalizing f f' with
  | zero =>
    funext i
    have e := (a (axis F i)).trans (b (axis F i)).symm
    rwa [s,LinearMap.id_apply,dot_axis,dot_axis] at e
  | succ k ih =>
    exact change_inj (q _ d).off (ih (Nat.le_of_succ_le d) (a.prev (q _ d)) (b.prev (q _ d)))

end NR15.Vote
