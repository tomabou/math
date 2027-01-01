import FastLDMI.Arms.Panel

/-! # Independent columns for the direct sum of all ports -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Panel.Ready
open Polar Polar.Bundle

variable {V G L K : Type} [Fintype V] [DecidableEq V] [Fintype G]
    [DecidableEq G] [Field K] [Fintype L] {g : V → G} {h : Heads g} {b : L → G}
    {C : Panel h b K} {d : Finset L} {p : ∀ i, Ports h K i}
    (r : C.Ready d p) {x : L} {u : H V → K}
include r

omit [Fintype G] in
theorem independent (v : L ⊕ L → K) (m : Supp (d.disjSum d) v) (z : v ᵥ* C.pair = 0) :
    v = 0 := by
  have item (x : L) (n : x ∈ d) : v (inl x) = 0 ∧ v (inr x) = 0 := by
    exact Point.free (r.busy x n).1 ((r.local_busy m n).symm.trans (by rw [z,atV_zero]))
  ext i
  rcases i with x|x
  · by_cases n : x ∈ d
    · exact (item x n).1
    exact m _ (by simpa)
  by_cases n : x ∈ d
  · exact (item x n).2
  exact m _ (by simpa)

theorem position (ok : On (product p) u) :
    ∃ v, Supp (d.disjSum d) v ∧ pos u = v ᵥ* C.pair := by
  classical
  have local_on := (on_iff g _ _).mp ok
  have coeff (x : L) : ∃ a c : K, x ∈ d → atV g (b x) (pos u) =
      a • Star.unitVec K (h (b x)) + c • (p (b x)).vec := by
    by_cases n : x ∈ d
    · obtain ⟨a,c,e⟩ := (Point.along (r.busy _ n).1 (local_on (b x))).1
      exact ⟨a,c,fun _ => e⟩
    exact ⟨0,0,fun i => (n i).elim⟩
  choose a c e using coeff
  let v : L ⊕ L → K :=
    Sum.elim (fun x => if x ∈ d then a x else 0) (fun x => if x ∈ d then c x else 0)
  have m : Supp (d.disjSum d) v := by
    rintro (x|x) n <;> simp at n <;> simp [v,n]
  refine ⟨v,m,eqV g fun i => ?_⟩
  by_cases k : ∃ x ∈ d, b x = i
  · obtain ⟨x,n,rfl⟩ := k
    rw [r.local_busy m n,e x n]
    simp only [v,Sum.elim_inl,Sum.elim_inr,if_pos n]
  have n : ∀ x ∈ d, b x ≠ i := fun x w z => k ⟨x,w,z⟩
  rw [local_idle m n]
  exact Point.vacuum (r.idle i n) (local_on i)

omit [Fintype L] in
theorem momentum (ok : On (product p) u) :
    orthogonal C.pair (d.disjSum d) (mom u) := by
  have local_on := (on_iff g _ _).mp ok
  rintro (x|x) n
  · simp at n
    change loneV _ _ (Star.unitVec K _) ⬝ᵥ mom u = _
    rw [dot_lone,Star.unit_dot]
    exact (Point.along (r.busy _ n).1 (local_on _)).2.1
  simp at n
  change loneV _ _ (C.column x) ⬝ᵥ mom u = _
  rw [dot_lone,(r.busy _ n).2]
  exact (Point.along (r.busy _ n).1 (local_on _)).2.2

theorem conormal : Conormal C.pair (d.disjSum d) (product p) :=
  ⟨plane (fun i => (p i).valid),r.independent,fun _ => r.position,fun _ => r.momentum⟩

omit [Fintype G] [Fintype L] in
theorem isolated {T : Type} {t : Finset T} {f : T → V}
    (e : Port.Isolated f t (Port.hub h)) {i : T} (n : i ∈ t) (m : x ∈ d) :
    b x ≠ g (f i) := by
  intro z
  have one (j : Part g (b x)) : j = h (b x) := by
    apply Subtype.ext
    have a := e.only i n j.val (by
      rw [Port.hub,j.property,z]
      exact e.fix i n)
    rw [a,z]
    exact (e.fix i n).symm
  apply (p (b x)).ray.ne
  ext j
  exact (congrArg (p (b x)).vec (one j)).trans (r.busy x m).1

omit [Fintype G] [Fintype L] in
theorem apart_terminals {T : Type} {t : Finset T} {f : T → V}
    (e : Port.Isolated f t (Port.hub h)) : apart C.pair (d.disjSum d) f t := by
  rintro (x|x) m i n
  · simp at m
    exact (different ⟨f i,rfl⟩ (r.isolated e n m)).1
  simp at m
  exact (different ⟨f i,rfl⟩ (r.isolated e n m)).2

end FastLDMI.Arms.Panel.Ready
