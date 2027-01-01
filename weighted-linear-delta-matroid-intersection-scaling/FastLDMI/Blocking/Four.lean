import FastLDMI.Blocking.Ray
import FastLDMI.Blocking.Minor

/-!
The even centre and the two-by-two steps are ordinary principal
regularity tests on the shell. This gives the four-position test
without division by a prescribed possibly zero entry.
-/

namespace FastLDMI.Blocking
open LDMI Root Finset

variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] {A : Mat U K}
  {e f p q : U}

private theorem four_direct (a : Alt A) (ef : e ≠ f) (pq : p ≠ q)
    (eq : e ≠ q) (fp : f ≠ p) (u : A e f = 0) (v : A p q = 0)
    (ep : A e p ≠ 0) :
    Reg A {e,f,p,q} ↔ minor A e f p q ≠ 0 := by
  have sep : Disjoint ({e,p} : Finset U) {f,q} := by simp [ef.symm,pq.symm,eq.symm,fp]
  have t := (pivot_correct (b := e) (r := p) a ep).reg a (a.pivot _ _) {f,q}
  have s : ({e,p} : Finset U) ∪ {f,q} = {e,f,p,q} := by ext; grind
  rw [Finset.symmDiff_eq_union sep,s,reg_two (a.pivot _ _)] at t
  have z : pivot A e p f q = lower A e p f q := by
    rw [pivot_old a ef.symm fp eq.symm pq.symm,u,v,a.skew p f]
    simp only [lower,div_eq_mul_inv]
    ring
  exact t.symm.trans (by rw [Edge,z,lower_ne ep])

theorem reg_four (a : Alt A) (ef : e ≠ f) (pq : p ≠ q)
    (sep : Disjoint ({e,f} : Finset U) {p,q}) (u : A e f = 0) (v : A p q = 0) :
    Reg A {e,f,p,q} ↔ minor A e f p q ≠ 0 := by
  have ep := (disjoint_left.mp sep (mem_insert_self e _ ) : e ∉ ({p,q} : Finset U))
  have fp := (disjoint_left.mp sep (show f ∈ _ from by simp) : f ∉ ({p,q} : Finset U))
  simp only [mem_insert,mem_singleton,not_or] at ep fp
  by_cases h : A e p ≠ 0
  · exact four_direct a ef pq ep.2 fp.1 u v h
  by_cases g : A f p ≠ 0
  · rw [insert_comm e f,four_direct a ef.symm pq fp.2 ep.1 (by rw [a.skew,u,neg_zero]) v g]
    exact ⟨cross_swap,cross_swap⟩
  constructor
  · intro r
    obtain ⟨i,hi,hp⟩ := r.row a (show p ∈ _ from by simp)
    have off := a.flip hp
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact (h off).elim
    · exact (g off).elim
    · exact (off (a.diag _)).elim
    · exact (hp v).elim
  · exact fun z => False.elim ((minor_col z).elim h g)

end FastLDMI.Blocking
