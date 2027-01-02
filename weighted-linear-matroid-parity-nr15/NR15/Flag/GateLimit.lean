import NR15.Flag.GateTrail

/-! A mixed side reading can be charged by any bound valid on each
of its monomials. The monomial needed for one copy may differ from
the one needed on another copy. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open Finset

def Limited (L k : ℕ) (hit earlier after : Prop) :=
  ∃ d ≤ k, Trail L d hit earlier after

theorem Limited.passage {n L : ℕ} {used : ℕ → ℕ} {hit earlier : ℕ → Prop}
    (t : ∀ i < n, Limited L (used i) (hit i) (earlier i) (earlier (i+1))) :
    Passage (range n) used hit earlier L := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj h prior
    have m := mem_range.mp hj
    clear hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
      · rwa [← eq]
      obtain ⟨_,_,w⟩ := t j (by omega)
      exact w.keep (ih lt (by omega))
  · intro i hi w b
    obtain ⟨_,g,t⟩ := t i (mem_range.mp hi)
    exact t.cheap w (g.trans_lt b)
  intro i hi w b
  obtain ⟨_,g,t⟩ := t i (mem_range.mp hi)
  exact t.large w (g.trans_lt b)

end NR15.Flag.Pf.Tag.Setting
