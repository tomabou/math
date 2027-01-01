import FastLDMI.DTree.Select

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Existence of an initial choice and the empty case -/

variable {z : Heads g} {q : V → ℤ} {l : ℤ} {S Q : Rep V K} {v : V → K}

omit [Fintype I] in
theorem exposed_empty (a : Heads g) : exposed a a = ∅ := by
  ext i; simp [exposed,paste,pattern]

theorem empty_case (a : Heads g) {t : K} (n : t ≠ 0) (F : Matrix Bool V K)
    (B : Matrix V V K) : IsUnit (table a (atoms K a) (bar t) F B).det := by
  rw [atoms_unit,exposed_empty,← Clear.coordinate]
  intro x y e p
  rw [coord_on] at p
  have w : y = 0 := funext fun i => p.1 i (by simp)
  rw [w,mulVec_zero,add_zero,bar_mul] at e
  refine ⟨?_,w⟩
  funext i
  cases i
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (congrFun e true))).resolve_left n
  exact (mul_eq_zero.mp (congrFun e false)).resolve_left n

theorem Best.empty (u : Best a z E F B) (k : IsUnit (table a (atoms K a) E F B).det) :
    z = a := by
  have t := u.2 _ k
  have v : active a a = ∅ := by ext; simp
  rw [v,card_empty,Nat.le_zero,card_eq_zero] at t
  funext j
  by_contra n
  have p : j ∈ active a z := mem_active.mpr n
  rw [t] at p
  simp at p

theorem offers (u : Power (Port.hub a) B h f) (n : r ≠ 0) :
    ∃ z, IsUnit (table a (atoms K z) (bar (r h)) (look h f r) B).det := by
  by_cases e : r h = 0
  · obtain ⟨d,w⟩ := u _ n e
    rw [← probes _ e] at w
    obtain ⟨z,_,p,_⟩ := found_header w
    exact ⟨z,p⟩
  exact ⟨a,empty_case a e _ _⟩

omit [Fintype V] in
theorem pattern_even (i h : V) : (pattern i h).card % 2 = 0 := by
  by_cases e : i = h
  · simp [e,pattern]
  have p : pattern i h = {i,h} := by
    ext j; simp only [pattern,mem_symmDiff,mem_insert,mem_singleton]; grind
  simp [p,e]

theorem Meets.even (m : Meets Q h r v) (p : Plane S) (u : Layer S q l Q) :
    Polar.Even S := by
  obtain ⟨i,w⟩ : ∃ i, v i ≠ 0 := by
    by_contra! z
    exact m.hit (by rw [show v = 0 from funext z,dotProduct_zero])
  have k := m.test.single u.plane m.point (bot_put ..)
    (i:=i) (by rw [X,top_put]; exact w)
  exact ((u.test _).mp k).1.even p (pattern_even ..)

end
end FastLDMI.DTree
