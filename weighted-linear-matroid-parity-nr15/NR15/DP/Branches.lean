import NR15.DP.Expense

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


structure Fork (R V : Finset ℕ) (a d : Col F) (i : ℕ) : Prop where
  ends : Ends R a d i
  row : i ∈ R
  transit : i ∈ V
  left : a i ≠ 0
  right : d i = 0
  live : Present R d

namespace Fork
variable (p : Fork R V a d i) (g : Open R V A)
include p g

theorem split : Miss R V A a d ↔
    Miss R V A (A i) d ∧ Miss R V A (A i) a := by
  have l : ∀ j ∈ R, i < j → d j = 0 := fun _ hj lt => (p.ends _ hj lt).2
  simpa using Miss.split (A:=A) (a:=a) (b:=d) (t:=0) g p.row p.transit p.left
    (by simpa using p.right) (by simpa using p.live) (by simpa using l)

theorem first (h : Charges R V A (A i) d D) (k : Early D i)
    (bt : Best R (Pair V A (A i) d) P) :
    Charges R V A a d (insert i D) := by
  have s := p.ends.best g.dag p.transit p.row p.left p.right bt
  refine ⟨insert_subset p.transit h.sub,fun v => False.elim (v.fail s.sub s.ok),?_⟩
  intro Q w j hj v
  rw [w.unique s] at v
  rcases mem_insert.mp hj with rfl|q
  · exact v.row.2 (mem_insert_self ..)
  exact h.win _ bt _ q (v.pivot p.ends g.dag p.row p.transit p.right
    (bt.ok.below g.dag bt.sub (p.ends.lower g.dag p.transit p.right)) s (k j q))

theorem second (v : Miss R V A (A i) d) (h : Charges R V A (A i) d D)
    (u : Charges R V A (A i) a E) : Charges R V A a d (insert i (D ∪ E)) := by
  have q := g.live i p.transit
  have t : Charges R V A (A i) a D := by
    refine ⟨h.sub,fun _ => h.fail v,?_⟩
    intro P w j hj
    exact (h.fail v j hj).dies (h.sub hj) w.ok w.sub
  have f : Charges R V A (A i) a (insert i (D ∪ E)) := by
    rw [← singleton_union]
    exact (Charges.touch p.transit (.refl ..)).join (t.join u)
  exact (f.change g q p.live v (d:=a) (fun _ _ _ => rfl)).swap g p.live

/-- A prefix-only probe against a long column. On failure the last
row becomes internal, so a subsequent visit can omit it. -/
theorem next (v : Miss R V A (A i) d) (h : Charges R V A (A i) d D)
    (u : Charges R V A d c E) (z : SameOutside R V A d c a) :
    Charges R V A a d (insert i (D ∪ E)) := by
  have m := u.zero g p.live z
  exact p.second g v h (m.change g p.live (g.live _ p.transit) v.swap
    (fun _ _ _ => rfl))

end Fork

end NR15.DP
