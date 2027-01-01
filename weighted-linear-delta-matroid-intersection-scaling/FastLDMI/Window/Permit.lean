import FastLDMI.Scan.Exact

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K} {P : Finset V}
  {i j : V} {φ : K →+* F} {u v : V → F}

/-!
# Partial scans admit every permitted choice

A partial scan need not be a scan of the smaller problem. It suffices
for the confirmed columns to give the upper bound on the restricted
system. Replacing each excluded coordinate by a singleton leaves every
permitted choice untouched and forces zero response on excluded arms.
-/

structure Settled (M : Model D) (s : State V K) (P : Finset V) : Prop where
  valid : s.Valid M
  hub : ∀ i ∈ P, D.hub i ∈ P
  keep : ∀ i ∈ P, s.tag i ∈ P
  side : ∀ i, 0 < s.stamp i → s.side i ∈ P
  lead : ∀ i, 0 < s.stamp i → i ∈ P
  quiet : ∀ i ∈ P, ¬ s.starts i
  done : ∀ i ∈ P, ¬ s.waits D i

def limited (P : Finset V) (m : V → V) (i : V) := if i ∈ P then m i else i

def spare (P : Finset V) (f : V → K) (i : V) := if i ∈ P then f i else 1

namespace Settled
variable (a : Settled M s P)
include a

theorem fixed (i : V) : limited P D.hub (limited P D.hub i) = limited P D.hub i := by
  by_cases p : i ∈ P
  · simp [limited,p,a.hub i p,a.valid.facts.prop.fix]
  simp [limited,p]

def frame (a : Settled M s P) : Frame (limited P D.hub) where
  tag := limited P s.tag
  kind j := if j ∈ P then s.kind j else .full
  group i := by
    by_cases p : i ∈ P
    · simp [limited,p,a.hub i p,a.valid.shape.star]
    simp [limited,p]

theorem mode (p : i ∈ P) : a.frame.mode i = s.mode i := by
  simp [Frame.mode,frame,limited,p,a.keep _ p]; rfl

theorem alone (p : i ∉ P) : a.frame.mode i = .full := by
  simp [Frame.mode,frame,limited,p]

theorem same (p : i ∈ P) :
    a.frame.tag j = a.frame.tag i ↔ j ∈ P ∧ s.tag j = s.tag i := by
  by_cases q : j ∈ P
  · simp [frame,limited,p,q]
  have t : j ≠ s.tag i := fun e => q (e.symm ▸ a.keep _ p)
  simp [frame,limited,p,q,t]

theorem single (p : i ∉ P) :
    a.frame.tag j = a.frame.tag i ↔ j = i := by
  by_cases q : j ∈ P
  · have t : s.tag j ≠ i := fun e => p (e ▸ a.keep _ q)
    simp [frame,limited,p,q,t,show j ≠ i from fun e => p (e ▸ q)]
  simp [frame,limited,p,q]

theorem off (p : i ∈ P) (o : s.mode i = .off) {b : Option V} (k : s.known b) :
    s.row D b i = 0 := by
  by_contra hit
  exact a.quiet i p ⟨o,a.valid.book.recorded k hit⟩

theorem ready (p : i ∈ P) (free : s.free D i) : 0 < s.stamp i :=
  Nat.pos_of_ne_zero fun z => a.done i p ⟨z,free⟩

end Settled

end
end FastLDMI.Gliding
