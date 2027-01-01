import FastLDMI.Audit.Calls.Dale

/-! # Local calls with the default eliminated

The same finite execution identifies both the actual invocation (for
every possible default) and the caller after its prefix and continuation.
The execution witness includes the elapsed time.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Audit.Calls Scaling
noncomputable section

theorem exact_call {A B C : Type} {p : Task A B} {x : A} {a : ℕ}
    {k : B → C × ℕ} {r : Pulse C} (h : Linked p x a k r) :
    ∃! w : B × ℕ, p x w.1 w.2 ∧
      (∀ fallback : B, Pulse.call p h.det x fallback = Pulse.invoke ⟨w.1,w.2⟩) ∧
      r.val = (k w.1).1 ∧ r.time = a + 1 + w.2 + (k w.1).2 := by
  obtain ⟨w,⟨e,v⟩,u⟩ := h.erase
  exact ⟨w,⟨e,v,h.trace _ _ e⟩,fun z g => u z ⟨g.1,g.2.1⟩⟩

open Global.Finder Polar Arms Gale Coast Shoal Crag Reef Ford Weir Arms.TJ Dale

/-- The initial order needs no domain restriction at all. -/
theorem dale {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Field K] [DecidableEq K] (d : Axis V) (C : Context U V K)
    (r : List V) (f : V → K) :
    ∀ l, ∃! w : List (Site V K) × ℕ,
      Dale.graph d C r f l w.1 w.2 ∧
      ∀ b, Pulse.call (Dale.graph d C r f) (Dale.det d C r f) l b =
        Pulse.invoke ⟨w.1,w.2⟩ := by
  intro l
  obtain ⟨P,t,n,e⟩ := Gale.run d l r C.hub C.form univ f
  exact (Linked.direct (p:=Dale.graph d C r f) (x:=l) (Dale.det d C r f) []
    ⟨P,n,t,e⟩).erase

end
end FastLDMI.Gate.Local
