import FastLDMI.Blocking.B6

/-!
Removing a forced pair from a low-grade path preserves the cofactor
direction if both positions are isolated from the remaining table.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U] {A : Mat U K}
  {P Q : Finset U} {o x y i : U}

theorem isolated_ray (a : Alt A) (e : Edge A o y)
    (ho : o ∉ Q) (hy : y ∉ Q) (left : ∀ j ∈ Q, A o j = 0)
    (right : ∀ j ∈ Q, A y j = 0) (nz : cof A Q i ≠ 0) :
    Ray (cof A (insert o (insert y Q))) (cof A Q) := by
  have hi := ((cof_ne a).mp nz).1
  have io : i ≠ o := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  have only (j) (hj : j ∈ insert o (insert y Q)) (h : Edge A y j) : j = o := by
    simp at hj
    rcases hj with rfl|rfl|hj
    · rfl
    · exact (h (a.diag _)).elim
    exact (h (right _ hj)).elim
  have h : cof A (insert o (insert y Q)) i ≠ 0 := by
    rw [leaf_cof a (mem_insert_self ..) (by simp) (by simp [hi]) io iy e only,
      show insert o (insert y Q) \ {o,y} = Q by ext; grind]
    exact ((cof_ne a).mp nz).2
  have z := cof_null a Q
  refine null_ray a h ⟨z.1.mono (by intro j hj; simp [hj]),?_⟩ ⟨i,nz⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|hj
  · exact mv_vanish z.1 left
  · exact mv_vanish z.1 right
  exact z.2 _ hj

namespace Records

variable {R : Records U K} {t : ℤ}

def tailGroup (R : Records U K) (o : U) (P : Finset U) := R.Group (R.D-R.g o) P

omit [DecidableEq U] [Fintype U] in
theorem tailGroup.above (h : R.tailGroup o P) (hi : i ∈ P) : R.g o < R.g i := by
  have := Group.low h hi
  omega

omit [DecidableEq U] [Fintype U] in
theorem tailGroup.out (h : R.tailGroup o P) : o ∉ P := fun e => lt_irrefl _ (h.above e)

theorem straight (hu : R.D ≥ 2 * R.g x) (h : R.tailGroup x Q)
    (step : R.g x = R.g o + 1) (hx : x ∈ R.E) (edge : Edge R.A o (R.m x))
    (nz : cof R.A (insert x Q) i ≠ 0) :
    R.tailGroup o ({x,R.m x} ∪ Q) ∧
    Ray (cof R.A (insert o ({x,R.m x} ∪ Q))) (cof R.A (insert x Q)) := by
  have p := R.record hx
  have e (j) (hj : j ∈ insert x Q) : R.g x ≤ R.g j ∧ R.g j ≤ R.D-R.g x := by
    rcases mem_insert.mp hj with rfl|hq
    · omega
    exact ⟨(h.above hq).le,Group.level h hq⟩
  have out : o ∉ insert x Q := fun k => by have := e _ k; omega
  have out' : R.m x ∉ insert x Q := fun k => by have := e _ k; omega
  refine ⟨(Group.raise h (u := R.D-R.g o) (by omega)).add hx (by omega) (by omega),?_⟩
  rw [show {x,R.m x} ∪ Q = insert (R.m x) (insert x Q) by ext; grind]
  exact isolated_ray R.alt edge out out'
    (fun j hj => R.zero (by have := e _ hj; omega))
    (fun j hj => R.zero (by have := e _ hj; omega)) nz

theorem tailGroup.count (h : R.tailGroup o P) (nz : cof R.A (insert o P) i ≠ 0) :
    (P.card:ℤ) = 2 * (R.g i - R.g o) := by
  have eq := (R.graded _).exposed R.alt nz
  rw [sum_insert h.out,Group.sum h] at eq
  unfold centre at eq
  omega

theorem cof_singleton (A : Mat U K) (o : U) : cof A {o} = basis o := by
  funext i
  by_cases h : i = o
  · subst i; simp [cof,del,basis,sign,orient]
  · simp [cof,del,basis,h]

end Records
end
end FastLDMI.Blocking
