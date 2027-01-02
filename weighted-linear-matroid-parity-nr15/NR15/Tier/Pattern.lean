import NR15.Tier.Geometry

/-!
Every endpoint agrees on a participating block with one of that
block's two incidence labels. No bits can vary outside the union.
These conclusions use connectivity after omitting a single block.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Geometry
open Finset
variable {C E I : Type} {edges : C → Finset E} (g : Geometry edges I)

theorem switch_bit (e f : E) (a b : Bool) (i : I)
    (eq : g.pat e a i = g.pat f b i) :
    g.pat e (!a) i = g.pat f (!b) i := by
  have d := g.alt_total e f a b i
  rw [eq] at d
  have p := Nat.add_left_cancel d
  cases x : g.pat e (!a) i <;> cases y : g.pat f (!b) i <;> simp_all

theorem anchor_val (z : C) (e : E) (a : Bool) :
    g.pat e a (g.anchor z) = (g.side z e ^^ a) := by
  cases a <;> simp [side, g.changes]

theorem opposing (z : C) (e : E) (a b : Bool) (n : a ≠ b) :
    g.pat e a (g.anchor z) ≠ g.pat e b (g.anchor z) := by
  rw [g.anchor_val,g.anchor_val]
  cases g.side z e <;> cases a <;> cases b <;> simp_all

theorem get_anchor (z : C) (a : Bool) :
    ∃ e ∈ edges z, g.bit z e (g.anchor z) = a := by
  obtain ⟨e,he,f,hf,n⟩ := g.varies z
  by_cases t : g.bit z e (g.anchor z) = a
  · exact ⟨e,he,t⟩
  refine ⟨f,hf,?_⟩
  cases p : g.bit z e (g.anchor z) <;>
    cases q : g.bit z f (g.anchor z) <;> cases a <;> simp_all

variable [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  (cy : Cycle edges)

include cy in
theorem norm_fixed (z : C) (e f : E) (i : I)
    (away : ∀ c, c ≠ z → i ∉ g.block c) :
    g.norm z e i = g.norm z f i := by
  apply g.separation.connected cy z (fun k => g.norm z k i) _ e f
  intro c n a ha b hb
  exact g.norm_out n ha hb i (away c n)

private theorem xor_cases (a b r s : Bool) (eq : (r ^^ a) = (s ^^ b)) :
    (a = r ∧ b = s) ∨ (a = !r ∧ b = !s) := by
  cases a <;> cases b <;> cases r <;> cases s <;> simp_all

theorem shared_value (z : C) (e f : E) (a b : Bool)
    (eq : g.pat e a (g.anchor z) = g.pat f b (g.anchor z))
    (i : I) (t : g.norm z e i = g.norm z f i) : g.pat e a i = g.pat f b i := by
  rw [g.anchor_val, g.anchor_val] at eq
  rcases xor_cases _ _ _ _ eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  · exact g.switch_bit _ _ _ _ _ t

include cy in
theorem on_block (z : C) (e f : E) (a b : Bool)
    (eq : g.pat e a (g.anchor z) = g.pat f b (g.anchor z))
    (i : I) (hi : i ∈ g.block z) : g.pat e a i = g.pat f b i := by
  have t := g.norm_fixed cy z e f i
    (fun c n => Set.disjoint_left.mp (g.sep z c (Ne.symm n)) hi)
  exact g.shared_value z _ _ _ _ eq _ t

include cy in
theorem witness (z : C) (e : E) (a : Bool) :
    ∃ f ∈ edges z, ∀ i ∈ g.block z, g.pat e a i = g.bit z f i := by
  obtain ⟨f,hf,t⟩ := g.get_anchor z (g.pat e a (g.anchor z))
  exact ⟨f,hf,g.on_block cy z _ _ _ _ t.symm⟩

include cy in
theorem fixed_out (z : C) {i : I} (hi : ∀ c, i ∉ g.block c)
    (e f : E) (a b : Bool) : g.pat e a i = g.pat f b i := by
  have aux (k : E) (c : Bool) :
      ∃ j ∈ edges z, g.pat k c i = g.bit z j i := by
    obtain ⟨j,hj,t⟩ := g.get_anchor z (g.pat k c (g.anchor z))
    have u := g.norm_fixed cy z k j i (fun d _ => hi d)
    exact ⟨j,hj,g.shared_value z _ _ _ _ t.symm _ u⟩
  obtain ⟨j,hj,t⟩ := aux e a
  obtain ⟨k,hk,s⟩ := aux f b
  exact t.trans ((g.agree z j hj k hk i (hi z)).trans s.symm)

end NR15.Tier.Incidence.Geometry
