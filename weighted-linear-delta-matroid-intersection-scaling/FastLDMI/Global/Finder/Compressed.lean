import FastLDMI.Global.Finder.Virtual
import FastLDMI.Global.Finder.Affordable
import FastLDMI.Blocking.TreeTask

/-! # Interface for capped parity with selected chains charged at their last label -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]

namespace Compressed
open Blocking.Tree Scaling
variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

/-- These are the three subsets of parameter space used at the physical root.
The first case may treat *every* star as ordered. -/
def Range (s : Slots V) (n goal c : ℕ) : Prop :=
  (goal^40 ≤ n^7 ∧ s.Ordered) ∨ (goal^2 ≤ n ∧ c^2*goal ≤ n) ∨ (n ≤ goal^2 ∧ c^2 ≤ goal)

structure Shape (s : Slots (Axes T I)) (H : Finset (Axes T I)) : Prop where
  valid : s.Valid
  full : s.usable = univ
  terminal : ∀ i, s.hub (inl i) = inl i
  isolated : ∀ i j, s.hub j = inl i → j = inl i
  heads : ∀ i ∈ H, s.hub i = i
  chain : ∀ i j, s.hub i ∈ H → s.hub i = s.hub j → s.height i = s.height j → i = j

structure Catalog where
  task : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K], Axis T → Axis (Axes T I) → ℕ → Slots (Axes T I) →
      Finset (Axes T I) → Query.Ordinary T (Axes T I) K

structure Uniform (p : Catalog) (c ε : ℝ) : Prop where
  pos : 0 < c
  det : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I)) n s H,
      Task.Deterministic (p.task (K:=K) tt ll n s H)
  run : ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I))
    {s : Slots (Axes T I)} {H : Finset (Axes T I)}
    {B : Matrix (Axes T I) (Axes T I) K} (live : Finset T) {goal n m w : ℕ},
    Shape s H → Range s n goal H.card →
    (∀ i j, s.hub i = s.hub j → B i j = 0) →
    Alt (rearrange s B) → (∀ d, Reg (rearrange s B) (axes ∅ d) → d = ∅) →
    0 < goal → goal ≤ n → 1 + Fintype.card T + 2*Fintype.card (Axes T I) ≤ n →
    n ≤ m^2 → goal ≤ w^2 →
    ∃ t d g, Task.Under (p.task tt ll n s H) (rearrange s B,live,goal) (t,d)
      (budget (fee c ε n) n m w (Shelf.charged s.track s.hub H d).card) ∧
      Query.Selected (rearrange s B) live goal t d g

end Compressed

end
end FastLDMI.Global.Finder
