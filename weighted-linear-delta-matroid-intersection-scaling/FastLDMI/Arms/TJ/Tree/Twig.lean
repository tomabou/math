import FastLDMI.Arms.TJ.Loom.Weave

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Tree

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {N N' : List (Loom.Block V K)} {o o' : Extended.Reply V K}
    {P L : List (Site V K)} {b z : ℕ}
open Shield Loom

def singleton (D : Finset V) (m : V → V) (A : Site V K) (i : V) (_ : ℕ) :=
  decide (i ∈ erased D m A.zone)

theorem audit (x : Input h B A D m) (v : Small h B A i) :
    Audit (erased D m A.zone) (leafBook A i) (singleton D m A i) := by
  intro j
  simp only [singleton,decide_eq_false_iff_not]
  constructor
  · intro e
    refine ⟨Star.unitVec K i,?_,?_,?_⟩
    · intro k h
      simp [show k ≠ i from fun y => e (y ▸ h)]
    · intro k h
      omega
    simp [leafBook,Site.base,v.away,v.away.symm]
  rintro ⟨r,w,_,q⟩ e
  exact q (by simp [leafBook,x.zero i e,w i e])

theorem unit_grade {Q : V → ℤ} :
    Fiber s Q (Q i) (Star.unitVec K i) := by
  intro j _ v
  by_cases h : j = i
  · rw [h]
  exact (v (by simp [h])).elim

theorem uniform (v : Small h B A i) {Q : V → ℤ} (w : Mono A.zone Q A.normal)
    (j : Fin 1) : Mono A.zone Q ((leafBook A i).arm j) := by
  have t : Fiber A.zone Q (Q i) (Star.unitVec K i) := unit_grade
  by_cases e : A.normal i = 0
  · simpa [leafBook,e] using t.mono
  have z := w i (by rw [v.pair];simp) e A.pivot v.active.mem
    (by rw [v.active.one];exact one_ne_zero)
  have f : Fiber A.zone Q (Q i) (Star.unitVec K A.pivot) := by rw [z];exact unit_grade
  exact (t.diff f (A.normal i)).mono

theorem single (x : Input h B A D m) (v : Small h B A i) :
    Coat.Raw h B A D m (leafBook A i) (leaf A i) (singleton D m A i) 100 :=
  ⟨v.rule,audit x v,fun _ _ w => uniform v w,Coat.partial_of_good v.good _⟩

end Tree

end
end FastLDMI.Arms.TJ
