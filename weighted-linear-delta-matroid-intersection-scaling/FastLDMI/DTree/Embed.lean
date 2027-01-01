import FastLDMI.DTree.Restricted
import FastLDMI.Arms.Finish.Valid

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The inverse column inside a larger principal pivot -/

variable {W : Type} [Fintype W] [DecidableEq W]
    {A Z : Mat W K} {M : Mat V K} {s : Finset V} {e : V → W}

omit [Fintype V] in
theorem column_at (r : Function.Injective e)
    (p : Pivot A (s.image e) Z) (b : Alt A) (q : Alt Z)
    (c : ∀ i ∈ s, ∀ j ∈ s, M i j = A (e i) (e j))
    (k : V) (h : k ∈ s) (i : V) (m : i ∈ s) :
    (∑ j ∈ s, M i j * Z (e j) (e k)) = Star.unitVec K k i := by
  let y := LDMI.basis (K:=K) (e k)
  let x := swapOn (s.image e) y (mv Z y)
  have sx : Supp (s.image e) x := by
    intro j n
    have w : j ≠ e k := by
      intro t; exact n (t.symm ▸ mem_image_of_mem e h)
    simp [x,swapOn,n,y,LDMI.basis,w]
  have t : mv A x (e i) = y (e i) := by
    rw [show mv A x = _ from (p.symm b q) y,swapOn,if_pos (mem_image_of_mem e m)]
  rw [mv_sum A sx,sum_image r.injOn] at t
  have j : y (e i) = Star.unitVec K k i := by
    simp [y,LDMI.basis,Star.unitVec,Pi.single_apply,r.eq_iff]
  refine Eq.trans ?_ (t.trans j)
  refine sum_congr rfl fun j n => ?_
  rw [c _ m _ n]
  simp [x,y,swapOn,mem_image_of_mem e n]

theorem unique_column (r : Function.Injective e) (u : Reg M s)
    (p : Pivot A (s.image e) Z) (b : Alt A) (q : Alt Z)
    (c : ∀ i ∈ s, ∀ j ∈ s, M i j = A (e i) (e j))
    {k : V} (h : k ∈ s) {x : V → K} (sx : Supp s x)
    (z : ∀ i ∈ s, mv M x i = Star.unitVec K k i) :
    ∀ i ∈ s, Z (e i) (e k) = x i := by
  let y := fun j => if j ∈ s then Z (e j) (e k) - x j else 0
  have sy : Supp s y := fun _ n => if_neg n
  have j : ∀ i ∈ s, mv M y i = 0 := by
    intro i m
    rw [mv_sum M sy]
    refine Eq.trans (b := ∑ j ∈ s, (M i j * Z (e j) (e k) - M i j * x j))
      (sum_congr rfl fun j n => by rw [show y j = _ from if_pos n,mul_sub]) ?_
    rw [sum_sub_distrib,column_at r p b q c k h i m,← mv_sum M sx,z i m,sub_self]
  intro i m
  exact sub_eq_zero.mp (by simpa [y,m] using u _ ⟨sy,j⟩ i)

variable {v : Signals g K} {d : Finset I} {f₀ : Axes T I → W}

theorem table_column (r : Function.Injective f₀)
    (t : Alt E) (n : Alt B) (y : Quiet a v d)
    (u : IsUnit (table a v E F B).det)
    (p : Pivot A ((window T d).image f₀) Z) (b : Alt A) (q : Alt Z)
    (c : ∀ i ∈ window T d, ∀ j ∈ window T d,
      table a v E F B i j = A (f₀ i) (f₀ j))
    {k : Axes T I} (h : k ∈ window T d) :
    clip d (fun i => Z (f₀ i) (f₀ k)) = clip d (((table a v E F B)⁻¹).col k) := by
  have l := unique_column r (clip_regular y t n u) p b q c h (clip_supp d _)
    (clip_solution y t n u h).2
  ext i
  by_cases m : i ∈ window T d
  · rw [clip,if_pos m]; exact l i m
  rw [clip,clip,if_neg m,if_neg m]

end
end FastLDMI.DTree
