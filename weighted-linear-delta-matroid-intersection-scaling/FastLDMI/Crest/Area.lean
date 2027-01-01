import FastLDMI.Crest.Column

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)


def mask (C : Finset V) (A : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => if j ∈ C then A i j else (1 : Matrix V V K) i j

def Stays (C : Finset V) (A : Matrix V V K) : Prop :=
  Borderless (inside C) A ∧ ∀ ⦃j⦄, j ∉ C → ∀ i, A i j = (1 : Matrix V V K) i j

theorem apply_mask (R : Matrix W V K) (j : W) :
    (R * mask C A) j i = if i ∈ C then (R*A) j i else R j i := by
  by_cases u : i ∈ C
  · simp [Matrix.mul_apply,mask,u]
  rw [if_neg u,Matrix.mul_apply,← Matrix.mul_one R] -- avoid changing lhs
  simp [mask,u,← Matrix.mul_apply]

theorem on_right (e : Stays C A) (d : i ∉ C) (R : Matrix W V K) (j : W) :
    (R * A) j i = R j i := by
  calc
    _ = (R * (1 : Matrix V V K)) j i := by simp only [Matrix.mul_apply,e.2 d]
    _ = _ := by rw [Matrix.mul_one]

theorem on_left (e : Stays C A) (r : Borderless (inside G) B) (z : Disjoint G C)
    (d : i ∈ G) (j : V) : (A*B) j i = B j i := by
  calc
    _ = ((1 : Matrix V V K) * B) j i := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro u _
      by_cases l : B u i = 0
      · simp [l]
      rw [e.2 (disjoint_left.mp z ((r l).mpr d)) j]
    _ = _ := by rw [Matrix.one_mul]

theorem Stays.mul (u : Stays C A) (v : Stays C B) : Stays C (A*B) :=
  ⟨u.1.mul v.1,fun _ d j => (on_right v d A j).trans (u.2 d j)⟩

theorem Stays.comm (u : Stays C A) (v : Stays G B) (z : Disjoint G C) :
    A * B = B * A := by
  ext j i
  by_cases d : i ∈ G
  · rw [on_left u v.1 z d,on_right u (disjoint_left.mp z d)]
  rw [on_right v d]
  by_cases h : i ∈ C
  · rw [on_left v u.1 z.symm h]
  rw [on_right u h,u.2 h j,v.2 d j]

theorem stays_mask (a₀ : Borderless (inside C) A) : Stays C (mask C A) := by
  refine ⟨?_,fun _ q _ => if_neg q⟩
  intro i j t
  by_cases h : j ∈ C
  · exact a₀ (by simpa [mask,h] using t)
  by_cases z : i = j
  · rw [z]
  exact (t (by simp [mask,h,Matrix.one_apply,z])).elim

theorem mask_mul (b₀ : Borderless (inside C) B) :
    mask C A * mask C B = mask C (A*B) := by
  ext i j
  rw [apply_mask]
  change _ = if j ∈ C then (A*B) i j else (1 : Matrix V V K) i j
  split
  next hj =>
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    by_cases h : B k j = 0
    · simp [h]
    simp [mask,show k ∈ C from (b₀ h).mpr hj]
  next h => exact if_neg h


end
end FastLDMI.Crest
