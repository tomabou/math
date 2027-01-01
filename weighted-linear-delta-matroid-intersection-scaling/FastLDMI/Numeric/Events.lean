import FastLDMI.Numeric.State

/-!
# Observation bills of concrete operations

An observation of a whole mask is a sequence of single-coordinate
observations. At an upper-band pivot every changed index has a fresh
membership. Consequently the bill counts exactly the physical flips.
-/

open Finset LDMI LDMI.Check
open scoped symmDiff

namespace FastLDMI.Numeric

open Scaling

section Masks

variable {T I : Type} [DecidableEq I] (x : Snapshot T I) (s : Finset I)

def inspect : Snapshot T I :=
  {x with marks := fun i => if i ∈ s then (x.marks i).update (x.member i) else x.marks i}

def changes : Finset I := s.filter (fun i => (x.marks i).fresh (x.member i))

theorem inspect_add {i : I} (h : i ∉ s) :
    inspect x (insert i s) = (inspect x s).note i := by
  simp only [inspect,Snapshot.note,Snapshot.member,if_neg h]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j; simp
  · simp [eq]

theorem changes_add {i : I} (h : i ∉ s) :
    (changes x (insert i s)).card =
      (changes x s).card + (inspect x s).rises i + (inspect x s).falls i := by
  rw [Nat.add_assoc,Snapshot.note_charge]
  have miss : i ∉ changes x s := fun m => h (mem_filter.mp m).1
  unfold changes at *
  unfold Snapshot.member at miss
  rw [filter_insert]
  simp only [inspect,Snapshot.member,if_neg h]
  split
  · rw [card_insert_of_notMem miss]
  · simp

variable [DecidableEq T]

theorem inspect_bill (b : I → ℤ) :
    ∃ a, Snapshot.Interval b x (inspect x s) a ∧ a.rent = 0 ∧
      a.up + a.down = (changes x s).card := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : inspect x ∅ = x := by simp [inspect]
    rw [eq]
    exact ⟨_,.empty _,rfl,by simp [changes,Bill.zero]⟩
  | @insert i s hi ih =>
    obtain ⟨a,p,r,k⟩ := ih
    rw [inspect_add _ _ hi,changes_add _ _ hi]
    refine ⟨_,p.trans (.note _ i (.empty _)),?_,?_⟩
    · simp [Bill.add,Bill.note,Bill.zero,r]
    · simp only [Bill.add,Bill.note,Bill.zero]
      omega

end Masks

variable {T V I K : Type} [DecidableEq T] [DecidableEq I]
  {x y : Face T I K} {B C : Tree T V} {b : I → ℤ}

theorem Face.watch_bill (x : Face T I K) (B : Tree T V) (b : I → ℤ) (s : Finset I) :
    ∃ a, Snapshot.Interval b (x.snap B) ((x.watch s).snap B) a ∧ a.rent = 0 ∧
      a.up + a.down = (changes (x.snap B) s).card :=
  inspect_bill (x.snap B) s b

omit [DecidableEq T] in
theorem Face.watch_seen [Fintype I] (x : Face T I K) :
    Chart.Seen (x.watch univ).marks (x.watch univ).origin := by
  intro i
  simp [Face.watch,Chart.record]

variable [Fintype T] [Fintype I] [Field K] {A M : Mat (Axes T I) K}
    {t : Finset T} {d : Finset I} {D : Data T I} {q : Cap} {r : Report}

namespace Valid

variable (a : Valid A b B x)
include a

theorem pivot_bill (h : x.chart.Step t d M) :
    Snapshot.Interval b (x.snap B) ((x.pivot M t d).snap B) .zero := by
  refine .exchange (y:=(x.pivot M t d).snap B) sdiff_subset rfl ?_ ?_ rfl (.empty _)
  · intro i hi
    exact if_neg (mem_sdiff.mp hi).2
  · have sub := h.chosen.1.1
    have eq : x.chart.live \ (x.chart.live \ t) = t := by ext; grind
    change total (Scaling.marked b (fun i => (x.marks i).z)) (x.origin ∆ d) =
      total (Scaling.marked b (fun i => (x.marks i).z)) x.origin +
      (∑ i ∈ x.chart.live \ (x.chart.live \ t), x.chart.price i)
    rw [eq]
    have z := h.chosen.2
    rw [a.signs.gap] at z
    omega

theorem marked_step_bill (seen : Chart.Seen x.marks x.origin)
    (h : x.chart.Step t d M) :
    ∃ q, Snapshot.Interval b (x.snap B) ((x.markedPivot M t d).snap B) q ∧
      q.rent = 0 ∧ q.up + q.down = d.card := by
  rw [Face.record_eq seen]
  obtain ⟨q,p,r,k⟩ := (x.pivot M t d).watch_bill B b d
  have eq : changes ((x.pivot M t d).snap B) d = d := by
    apply filter_true_of_mem
    intro i hi
    exact (Face.fresh_flip seen i d).trans (decide_eq_true hi)
  rw [eq] at k
  refine ⟨_,(a.pivot_bill h).trans p,?_,?_⟩
  · simp [Bill.add,Bill.zero,r]
  · simpa [Bill.add,Bill.zero] using k

theorem batch_bill (seen : Chart.Seen x.marks x.origin)
    (tr : x.Marked D q y r) :
    ∃ q, Snapshot.Interval b (x.snap B) (y.snap B) q ∧
      q.rent = 0 ∧ q.up + q.down = r.flips := by
  induction tr with
  | finish | failed => exact ⟨_,.empty _,rfl,rfl⟩
  | @more x y cap t d M g s h _ _ _ _ _ _ ih =>
    obtain ⟨q,p,r,k⟩ := a.marked_step_bill seen h
    have v : Valid A b B (x.markedPivot M t d) := by
      rw [Face.record_eq seen]
      exact (a.pivot h).watch _
    obtain ⟨w,z,e,l⟩ := ih v (Chart.seen_record _ _)
    refine ⟨_,p.trans z,?_,?_⟩
    · simp [Bill.add,r,e]
    · simp only [Bill.add,addStep]
      omega

theorem open_bill {m : Bool} (op : x.Open m y) :
    ∃ q, Snapshot.Interval b (x.snap B) (y.snap B) q ∧ q.rent = 0 ∧
      (m = false → q.up + q.down = 0) := by
  rcases op with rfl|⟨M,d,s,h,e,rfl⟩
  · exact ⟨_,.empty _,rfl,fun _ => rfl⟩
  obtain ⟨q,p,r,k⟩ := (x.pivot M ∅ d).watch_bill B b s
  refine ⟨_,(a.pivot_bill h).trans p,?_,?_⟩
  · simp [Bill.add,Bill.zero,r]
  · intro f
    simp only [Bill.add,Bill.zero,Nat.zero_add,k,e f]
    simp [changes]

theorem consume_bill {m : Bool} (op : x.Consume m y) :
    ∃ q, Snapshot.Interval b (x.snap B) (y.snap B) q ∧ q.rent = 0 ∧
      q.up + q.down ≤ Fintype.card I ∧ (m = false → q.up + q.down = 0) := by
  rcases op with ⟨_,rfl⟩|⟨M,t,d,s,h,_,_,e,rfl⟩
  · exact ⟨_,.empty _,rfl,Nat.zero_le _,fun _ => rfl⟩
  obtain ⟨q,p,r,k⟩ := (x.pivot M t d).watch_bill B b s
  refine ⟨_,(a.pivot_bill h).trans p,?_,?_,?_⟩
  · simp [Bill.add,Bill.zero,r]
  · simp only [Bill.add,Bill.zero,Nat.zero_add,k]
    exact card_le_univ _
  · intro f
    simp only [Bill.add,Bill.zero,Nat.zero_add,k,e f]
    simp [changes]

end Valid
end FastLDMI.Numeric
