import NR15.Flag.OrderedBraid

/-! The actual stack of resets is an admissible valuation route.
Its consecutive corrections are distinct modulo the later prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}

namespace Braid
variable (c : Braid w tip ord pos)

theorem entries : Ratio.Sorted c.jump c.n c.stack := Ratio.sorted _ _

theorem switched (h : i+1 < c.stack.1) :
    ¬ Leads (priorSpan w (pos (c.item (c.stack.2 (i+1)))))
      (c.q (c.stack.2 (i+1))) (c.q (c.stack.2 i)) := by
  let k := c.stack.2 (i+1) - 1
  have t : k + 1 = c.stack.2 (i+1) :=
    Nat.sub_add_cancel <| Nat.succ_le_of_lt (Nat.zero_lt_of_lt (c.entries.increasing i h))
  have u : k + 1 < c.n := t.trans_lt (c.entries.bounds _ h)
  obtain ⟨b,d⟩ := c.entries.links i h
  have e : c.q (c.stack.2 i) = c.pointer k := congrArg c.q d.symm
  rw [e,← t]
  intro g
  obtain ⟨a,v,p⟩ := c.replaces (i:=k) (by omega)
  exact c.reset k u b (g.trans ⟨a,v,earlier_le (c.early k u).le p⟩)

def route : Route w tip ord pos where
  n := c.stack.1
  entry := c.item ∘ c.stack.2
  correction := c.q ∘ c.stack.2
  coeff := c.coeff ∘ c.stack.2
  present _ m := c.present _ (c.entries.bounds _ m)
  sorted _ m := c.ordered _ _ (c.entries.increasing _ m) (c.entries.bounds _ m)
  changed _ m := c.switched m

theorem clear_next : ∀ i, i+1 < c.route.n →
    c.route.correction i (tip (c.route.entry (i+1))) = 0 :=
  fun i h => c.clear _ (c.entries.bounds i (Nat.lt_of_succ_lt h)) _ (c.entries.bounds _ h)

theorem window (h : i < c.n) (u : j+1 < c.route.n) (v : c.offset i = c.stack.2 j) :
    ord (c.route.entry j) ≤ ord (c.item i) ∧ ord (c.item i) < ord (c.route.entry (j+1)) := by
  refine ⟨?_,c.ordered _ _ (c.entries.next u v) (c.entries.bounds _ u)⟩
  have b : c.stack.2 j ≤ i := v ▸ Ratio.le c.jump i
  rcases b.eq_or_lt with e|e
  · exact (congrArg (ord ∘ c.item) e).le
  exact (c.ordered _ _ e h).le

end Braid
end NR15.Flag.Ordered.TF
