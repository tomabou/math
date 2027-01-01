import FastLDMI.ScalingFinal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Observations on actual supports

An ordinary digit state remembers the unconsumed terminal set, a chosen
support and dual quantities. A certificate uses one fixed feasibility
predicate for the entire digit. The following lemmas prove the effect of
observing one coordinate on the current support, on every competing support
and on the dual certificate. Batches can be handled one coordinate at a time.
-/

namespace FastLDMI.Scaling

open Finset

variable {T I : Type}

theorem total_shift {f g : I → Int} {s : Finset I} {δ : Int}
    (h : ∀ i ∈ s, g i ≤ f i + δ) :
    total g s ≤ total f s + s.card * δ := by
  have e := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at e
  exact e

theorem total_one [DecidableEq I] {f g : I → Int} (i : I) (s : Finset I)
    (h : ∀ j, j ≠ i → g j = f j) :
    total g s = total f s + (if i ∈ s then g i - f i else 0) := by
  have point : ∀ j ∈ s, g j = f j + if j = i then g i - f i else 0 := by
    intro j _
    by_cases e : j = i
    · subst j
      rw [if_pos rfl]
      omega
    · rw [if_neg e, h j e, add_zero]
  unfold total
  rw [sum_congr rfl point,sum_add_distrib,sum_ite_eq' s i (fun _ => g i - f i)]

structure Snapshot (T I : Type) where
  live : Finset T
  chosen : Finset I
  marks : I → Mark
  dual : T → Int
  length : Nat

namespace Snapshot

def z (s : Snapshot T I) (i : I) := (s.marks i).z

def cost (s : Snapshot T I) (b : I → Int) (u : Finset I) := total (marked b s.z) u

def paid (s : Snapshot T I) (b : I → Int) := s.cost b s.chosen

def potential (s : Snapshot T I) (b : I → Int) :=
  s.paid b + total s.dual s.live + s.length

variable [DecidableEq T]

/-- `R V u` means the original instance of this digit permits the
support `u` with all terminals except `V` selected. The two inequalities
are the consequences of the cut lower bound needed for accounting. -/
structure Certified (R : Finset T → Finset I → Prop) (b : I → Int)
    (s : Snapshot T I) : Prop where
  realization : R s.live s.chosen
  lower : ∀ V ⊆ s.live, ∀ u, R V u →
      s.paid b + total s.dual (s.live \ V) ≤ s.cost b u
  full : ∀ u, R ∅ u → s.potential b ≤ s.cost b u

theorem Certified.finish {R : Finset T → Finset I → Prop} {s : Snapshot T I} {b : I → Int}
    (h : Certified R b s) (done : s.live = ∅) :
    Minimum (R ∅) (marked b s.z) s.chosen := by
  have a := h.realization
  rw [done] at a
  refine ⟨a,fun u hu => ?_⟩
  have e := h.full u hu
  simp only [potential,paid,cost,done,total,sum_empty,add_zero] at e
  unfold total
  omega

variable [DecidableEq I]

def member (s : Snapshot T I) (i : I) : Bool := decide (i ∈ s.chosen)

/-- One observation. No other coordinate or part of the state changes. -/
def note (s : Snapshot T I) (i : I) : Snapshot T I :=
  {s with marks := Function.update s.marks i ((s.marks i).update (s.member i))}

def rises (s : Snapshot T I) (i : I) := (s.marks i).rise (s.member i)

def falls (s : Snapshot T I) (i : I) := (s.marks i).fall (s.member i)

variable (s : Snapshot T I) (b : I → Int) (i : I)

omit [DecidableEq T] in
theorem note_charge :
    s.rises i + s.falls i = if (s.marks i).fresh (s.member i) then 1 else 0 :=
  Mark.charge _ _

omit [DecidableEq T] in
theorem note_cost (u : Finset I) :
    (s.note i).cost b u = s.cost b u +
      (if i ∈ u then 4 * (s.falls i : Int) - 4 * (s.rises i : Int) else 0) := by
  unfold cost
  have e : ∀ j, j ≠ i → marked b (s.note i).z j = marked b s.z j := by
    intro j h
    simp [marked,z,note,h]
  rw [total_one i u e]
  simp only [marked,z,note,Function.update_self,price,Mark.delta,rises,falls]
  split <;> omega

omit [DecidableEq T] in
theorem note_paid : (s.note i).paid b = s.paid b - 4 * (s.rises i : Int) := by
  change (s.note i).cost b s.chosen = s.cost b s.chosen - _
  rw [note_cost]
  by_cases h : i ∈ s.chosen
  · have e : s.falls i = 0 := by simp [falls,Mark.fall,member,h]
    rw [if_pos h,e]
    omega
  · have e : s.rises i = 0 := by simp [rises,Mark.rise,member,h]
    rw [if_neg h,e]
    omega

omit [DecidableEq T] in
theorem note_potential :
    (s.note i).potential b = s.potential b - 4 * (s.rises i : Int) := by
  unfold potential
  rw [note_paid]
  simp only [note]
  omega

omit [DecidableEq T] in
theorem note_competitor (u : Finset I) :
    s.cost b u - 4 * (s.rises i : Int) ≤ (s.note i).cost b u := by
  rw [note_cost]
  split <;> omega

omit [DecidableEq T] in
theorem note_sum [Fintype I] :
    total (s.note i).z univ = total s.z univ + (s.rises i : Int) - (s.falls i : Int) := by
  have e : ∀ j, j ≠ i → (s.note i).z j = s.z j := by
    intro j h
    simp [note,z,h]
  rw [total_one i univ e,if_pos (mem_univ _)]
  simp only [note,z,Function.update_self,Mark.delta,rises,falls]
  omega

theorem Certified.note {R : Finset T → Finset I → Prop} {b : I → Int}
    {s : Snapshot T I} (h : Certified R b s) (i : I) : Certified R b (s.note i) := by
  refine ⟨h.realization,?_,?_⟩
  · intro V hv u hu
    have e := h.lower _ hv _ hu
    have f := s.note_competitor b i u
    rw [note_paid]
    change s.paid b - _ + total s.dual (s.live \ V) ≤ _
    omega
  · intro u hu
    have e := h.full _ hu
    have f := s.note_competitor b i u
    rw [note_potential]
    omega

end Snapshot
end FastLDMI.Scaling
