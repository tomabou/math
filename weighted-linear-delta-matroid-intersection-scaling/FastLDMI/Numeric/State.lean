import FastLDMI.Numeric.Laws
import FastLDMI.ScalingBudget

/-!
# Connecting physical charts, numerical certificates and observations

The feasibility predicate in this file is fixed throughout a digit.
Numerical changes of price, a support pivot, observation of arbitrary
real pairs and a cache release each preserve the invariant attached to
this predicate. No knowledge of a solution found by later steps is used.
-/

open Finset LDMI LDMI.Check
open scoped symmDiff

namespace FastLDMI.Numeric

open Scaling

variable {T V I K : Type} {x y : Face T I K} {B C : Tree T V}

def Face.snap (x : Face T I K) (B : Tree T V) : Snapshot T I :=
  ⟨x.chart.live,x.origin,x.marks,x.chart.price,B.lengthSum⟩

variable [Fintype T] [Fintype I] [Field K] [DecidableEq T] [DecidableEq I]
  {A M : Mat (Axes T I) K} {b : I → ℤ} {t : Finset T} {d s : Finset I}
  {D : Data T I} {c : Cap} {r : Report}

def realization (A : Mat (Axes T I) K) (U : Finset T) (o : Finset I) :=
  Reg A (axes (univ \ U) o)

omit [DecidableEq I] in
theorem realization_empty (A : Mat (Axes T I) K) : realization A ∅ = Complete A := by
  funext f
  simp [realization,Complete]

namespace Face

omit [Fintype T] [Fintype I] [Field K] [DecidableEq T] in
theorem watch_empty (x : Face T I K) : x.watch ∅ = x := by
  simp [watch]

omit [Fintype T] [Fintype I] [Field K] [DecidableEq T] in
theorem watch_sign (sign : x.chart.Signed (marked b (fun i => (x.marks i).z)) x.origin)
    (s : Finset I) :
    (x.watch s).chart.Signed (marked b (fun i => ((x.watch s).marks i).z)) (x.watch s).origin := by
  funext i
  simp only [watch,show x.chart.fee = _ from sign,Chart.record,marked,change]
  by_cases hi : i ∈ s
  · have e := Mark.flip_update (x.marks i) (Bits.flag x.origin i) (b i)
    simp only [Mark.flipCost,Bits.flag,decide_eq_true_eq] at e
    simp only [hi,true_and,Bits.flag]
    exact e.symm
  · simp [hi]

omit [Fintype T] [Fintype I] [Field K] [DecidableEq T] in
theorem fresh_flip (seen : Chart.Seen x.marks x.origin) (i : I) (d : Finset I) :
    (x.marks i).fresh (Bits.flag (x.origin ∆ d) i) = decide (i ∈ d) := by
  simp only [Mark.fresh,seen i,Bits.flag,mem_symmDiff]
  by_cases ho : i ∈ x.origin <;> by_cases hd : i ∈ d <;> simp [ho,hd]

omit [Fintype T] [Fintype I] [Field K] in
theorem record_eq (seen : Chart.Seen x.marks x.origin)
    (M : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    x.markedPivot M t d = (x.pivot M t d).watch d := by
  have e (i : I) (hi : i ∉ d) : Chart.record x.marks (x.origin ∆ d) i = x.marks i := by
    simp [Chart.record,Mark.update,fresh_flip seen,hi]
  simp only [markedPivot,watch,pivot,Chart.forward,fresh_flip seen,decide_eq_true_eq,
    and_self,Nat.cast_zero,ite_self,add_zero]
  congr 1
  funext i
  by_cases h : i ∈ d
  · exact (if_pos h).symm
  · rw [if_neg h,e _ h]

omit [Fintype T] [Fintype I] [Field K] [DecidableEq T] in
theorem watch_gap (x : Face T I K) (s : Finset I) (u : Finset T) (f : Finset I) :
    x.chart.gap u f ≤ (x.watch s).chart.gap u f := by
  unfold Chart.gap
  refine sub_le_sub (by
    apply sum_le_sum
    intro i _
    simp only [watch]
    split <;> omega) le_rfl

omit [DecidableEq T] in
theorem watch_stopped (s : Finset I) (nn : x.chart.nonneg) (stop : x.chart.stopped) :
    (x.watch s).chart.stopped := by
  intro u f h
  have old : x.chart.valid u f := h.1
  exact stop _ _ ⟨old,le_antisymm ((x.watch_gap _ _ _).trans h.2.le) (nn u f old)⟩

end Face

namespace Valid

variable (a : Valid A b B x)
include a

theorem certified : Snapshot.Certified (realization A) b (x.snap B) := by
  refine ⟨a.origin.member,?_,?_⟩
  · intro V sub u ok
    change V ⊆ x.chart.live at sub
    have v : x.chart.valid (x.chart.live \ V) (x.origin ∆ u) := by
      rw [a.origin.2,xor_cancel]
      have e : (univ \ x.chart.live) ∪ (x.chart.live \ V) = univ \ V := by
        ext; grind
      rw [e]
      exact ⟨sdiff_subset,ok⟩
    have h := a.lower.nonneg _ _ v
    rw [a.signs.gap,xor_cancel] at h
    change total (marked b (fun i => (x.marks i).z)) x.origin +
      (∑ i ∈ x.chart.live \ V, x.chart.price i) ≤ total (marked b (fun i => (x.marks i).z)) u
    omega
  · intro u ok
    rw [realization_empty] at ok
    have h := a.origin.competitor a.signs a.lower ok
    rw [a.odd.full] at h
    exact h

theorem complete : ∃ f, x.chart.valid x.chart.live f := by
  obtain ⟨e,ok⟩ := a.feasible
  exact ⟨_,a.origin.against ok⟩

theorem even : x.chart.live.card % 2 = 0 := Tree.even_live a.origin.1 a.complete

theorem reset : Valid A b B x.reset :=
  ⟨a.origin,a.signs,a.lower,a.shape,a.odd,a.aligned,a.feasible⟩

theorem watch (s : Finset I) : Valid A b B (x.watch s) :=
  ⟨a.origin,Face.watch_sign a.signs s,fun u f v => (a.lower u f v).trans (x.watch_gap s u f),
    a.shape,a.odd,a.aligned,a.feasible⟩

theorem pivot (step : x.chart.Step t d M) : Valid A b B (x.pivot M t d) :=
  ⟨a.origin.step step 0,a.signs.step M t d,step.next_lower a.lower 0,
    a.shape,a.odd.consume step.chosen.1.1 (a.lower.zero step.chosen),
    a.aligned.forward M t d 0,a.feasible⟩

theorem shift (q : B.Preserved C x.chart.live) : Valid A b C x :=
  ⟨a.origin,a.signs,q.equiv.lower a.origin.1 a.lower,q.shape,q.odd,
    a.aligned.transfer q.equiv,a.feasible⟩

theorem marked (seen : Chart.Seen x.marks x.origin) (trace : x.Marked D c y r) :
    Valid A b B y ∧ Chart.Seen y.marks y.origin := by
  induction trace with
  | finish | failed => exact ⟨a,seen⟩
  | @more x y q t d M g s step _ _ _ _ _ _ ih =>
    apply ih
    · rw [Face.record_eq seen]
      exact (a.pivot step).watch _
    · exact Chart.seen_record _ _

theorem open_cache {m : Bool} (op : x.Open m y) :
    Valid A b B y ∧ y.chart.live = x.chart.live ∧
      (x.chart.stopped → y.chart.stopped) := by
  rcases op with rfl|⟨M,d,s,h,_,rfl⟩
  · exact ⟨a,rfl,id⟩
  refine ⟨(a.pivot h).watch s,by simp [Face.watch,Face.pivot,Chart.forward],?_⟩
  intro stop
  apply Face.watch_stopped s (a.pivot h).lower.nonneg
  intro v f hv
  have p := (h.next_unmarked.mp hv).2
  rw [empty_union] at p
  exact stop _ _ p

variable [DecidableEq V]

theorem normalized {order : List V} (all : ∀ i, i ∈ order) :
    Valid A b (B.normalize x.chart.live order) x :=
  a.shift (Tree.normalized a.shape a.odd all).kept

theorem raise {P : Finset V} {ind : Bool} {c : Option ℕ} {order : List V} {w : V → ℕ}
    (all : ∀ i, i ∈ order) (indep : B.Independent P)
    (wd : B.Width x.chart P ind (B.limit c order) w) :
    Valid A b (B.shorten w) (x.raise (B.prices w)) :=
  ⟨a.origin.move _,a.signs,wd.move all indep a.shape a.origin.1 a.lower,
    a.shape.shorten _,a.odd.shorten _,a.aligned.shorten a.shape (wd.legal all indep),a.feasible⟩

end Valid
end FastLDMI.Numeric
