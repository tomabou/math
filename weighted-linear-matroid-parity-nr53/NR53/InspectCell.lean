import NR53.InspectCheck
import NR53.CellSample
import NR53.InspectionMode

/-! Both block names are recovered using the parent arrays. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor
variable {F : Type} [Field F] [DecidableEq F]

namespace ICase
variable (w : ICase F)

def seed : Climber := (index w.u,w.src,w.dst,Tape.nil,Tape.nil)
def start := (w.seed,widthOf w.u.1)
def baseTest :=
  decide (w.i < ((shelves w.u).1 w.high).1) && decide (w.j < ((shelves w.u).1 w.low).1) &&
    adjacent w.u w.src w.dst

def fields := (w.u,w.src,w.dst)
def raised := (w.baseTest,w.same,w.stop,w.start,w.fields)

theorem budget : Budget (fee (F := F)) := fun w => w.covers _

theorem paid_fields : Paid F (raw (F := F)) raised fee := by
  have r := Fixed.var (F := F) (X := (Band × ℕ) × Desk (Frame F))
  have u := r.snd.snd.snd.snd.snd
  have a := u.snd.snd.snd.snd
  have l := a.fst.get (r.fst.fst.fst.seq fixed_high)
  have m := a.fst.get (r.fst.fst.seq fixed_low)
  have x := l.snd.get r.fst.fst.snd
  have y := m.snd.get r.fst.snd
  have test := ((r.fst.fst.snd.lt l.fst).both (r.fst.snd.lt m.fst)).both (fixed_adjacent u x y)
  have left := a.snd.snd.get x
  have right := a.snd.snd.get y
  have same := left.fst.eq right.fst
  have d := ((Fixed.num 2).times r.fst.fst.fst.fst.snd).inc (.num 1)
  have st := d.pair (a.fst.pair (left.pair (right.pair u)))
  have init := (fixed_index u).pair (x.pair (y.pair (Tape.fixed_nil.pair Tape.fixed_nil)))
  have scan := init.pair (fixed_widthOf u.fst)
  exact (test.pair (same.pair (st.pair (scan.pair (u.pair (x.pair y)))))).paid raw budget

theorem paid_signal : Paid F (raw (F := F)) signal fee := by
  have f := paid_fields (F := F)
  have h : ∀ w : ICase F, climbFee w.seed ≤ w.fee := by
    intro w
    change (limit w.u:ℝ)+1 ≤ _
    have l : (1:ℝ) ≤ limit w.u := by exact_mod_cast w.levels
    exact le_trans (by linarith) (w.ample _)
  have b := f.snd.snd.snd.fst.fst.seq
    (((paid_different (F := F)).pull (seed (F := F))).mono h)
  exact (f.fst.pair b).thenFixed (Fixed.left.both Fixed.right) budget

end ICase

/-! The ascent is controlled by the size of the pending batch. A long
search for a pivot is billed only when a basic entrance is consumed. -/
namespace ICase.Impact
variable {w : ICase F} (v : w.Impact)

theorem length_le (v : w.Impact) : v.size ≤ widthOf w.u.1 := by
  rw [w.showing.book.width,← card_span]
  have q := source w.ok
  exact countIn_le q.2.2.1 (listed_label q v.both.listed.1).1 (listed_label q v.both.listed.2).1 v.found

abbrev reply := report ident (index w.u) w.s v.f

theorem trace (v : w.Impact) : Guard.Trace different climbStep w.seed v.size v.reply := by
  have q := source w.ok
  unfold seed
  rw [v.both.src_eq,v.both.dst_eq]
  exact arm_trace (w.showing.named w.ok) (setup_bank w.cap) q (available w.cap w.ok)
    (history w.cap w.ok).1 q.2.2.1.tracked.table.budget v.both.listed.1 v.both.listed.2 v.found

theorem climb (v : w.Impact) : ((v.size:ℝ)+1)*climbFee w.seed ≤ w.fee := by
  obtain ⟨b,p⟩ := v.accounted
  exact Sample.climb_fee (a := w.toSample) (z := w.result) p

theorem height (v : w.Impact) : (v.size:ℝ) ≤ w.fee := by
  apply le_trans _ v.climb
  exact le_trans (by simp : (v.size:ℝ) ≤ v.size+1)
    (le_mul_of_one_le_right (by positivity) (fee_pos _))

theorem forward (v : w.Impact) :
    ((v.reply.2.2.2.1.1 + v.reply.2.2.2.2.1 : ℕ):ℝ) ≤ w.fee := by
  have e : v.reply.2.2.2.1.1 + v.reply.2.2.2.2.1 = v.size := by
    simp only [reply,report,point,Tape.raw,List.length_reverse,size,countIn,arm_names,
      List.length_append]
  rw [e]
  exact v.height

theorem link (v : w.Impact) : ((v.arms.2.2.2.2.1:ℝ)+2)*limit w.u ≤ w.fee := by
  obtain ⟨b,p⟩ := v.accounted
  exact Sample.link_fee (a := w.toSample) (z := w.result) p

theorem scan_budget (e : v.arms.1 = v.arms.2.1) :
    ((scans w.u v.arms.1:ℝ)+1)*limit w.u ≤ w.fee := by
  obtain ⟨z,m⟩ := v.entered (ident_inj e)
  obtain ⟨_,_,a,_,_,_,eq⟩ := both_heads (setup_bank w.cap) v.scan v.found m
  have pos : 1 ≤ v.size := by
    have g := List.length_pos_of_mem (first_mem a)
    unfold size countIn
    rw [arm_names,List.length_append]
    omega
  apply Sample.scan_fee (a := w.toSample) (z := w.result) (v.new_pay m) v.f.left pos
  intro h
  rw [eq,h]
  rfl

theorem high (v : w.Impact) : (v.arms.2.2.1.1:ℝ) ≤ w.fee := by
  apply le_trans _ v.height
  exact_mod_cast (show (entrances w.s v.f.high).length ≤ v.size by
    unfold size countIn;rw [arm_names,List.length_append];omega)

theorem volume (v : w.Impact) : (v.arms.2.2.2.2.1:ℝ)*(4*w.r+2) ≤ w.fee := by
  obtain ⟨b,p⟩ := v.accounted
  exact Sample.sort_fee (a := w.toSample) (z := w.result) p

theorem count (v : w.Impact) : (v.arms.2.2.2.2.1:ℝ) ≤ 4*w.r+2 := by
  have h := count_rows w.cap w.sz w.ok (history_pool w.cap w.ok)
    v.both.listed.1 v.both.listed.2 v.found
  exact_mod_cast (h.trans (Nat.le_add_right _ 2))

theorem strands (v : w.Impact) :
    ((w.left.2.1+w.right.2.1 : ℕ):ℝ) ≤ 4*w.r+2 := by
  have eq : w.left.2.1 + w.right.2.1 = 4*w.k+2 := by
    unfold left right
    rw [v.both.src_eq,v.both.dst_eq]
    exact switch_bound (setup_bank w.cap) v.scan (index w.u) w.showing.slots Tape.nil
  rw [eq]
  have h := w.round
  exact_mod_cast (show 4*w.k+2 ≤ 4*w.r+2 by omega)

end ICase.Impact

/-! Complete implementation of an inspection. The ghost fork in the
specification is produced by paid_climb from the raw tables. -/
namespace ICase
variable (w : ICase F)

abbrev Live (F : Type) [Field F] [DecidableEq F] := {w : ICase F // w.signal = true}
abbrev Active (F : Type) [Field F] [DecidableEq F] := {j : Live F // j.val.same = true}

def caseOf (i : Active F) : i.val.val.Impact :=
  Classical.choice (impact i.val.property i.property)

def next := if h : w.signal then
    if e : w.same then (caseOf ⟨⟨w,h⟩,e⟩).paidResult else w.stop
  else wrap w.u

theorem correct (w : ICase F) : w.Yields w.result w.next := by
  unfold next
  split
  · rename_i h
    split
    · rename_i e
      exact (caseOf ⟨⟨w,h⟩,e⟩).correct
    · rename_i e
      obtain ⟨x,y,m⟩ := matched h
      exact m.success e
  · rename_i h
    rw [skipped h]
    exact w.idle

abbrev job (i : Active F) := i.val.val
abbrev work (i : Active F) := (job i).fee
abbrev linear (i : Active F) : ℝ := 4*(job i).r + 2

theorem paid_merge : Paid F (fun i : Active F => (job i).raw)
    (fun i => (caseOf i).paidResult) work := by
  have h : Budget (work (F := F)) := fun i => budget _
  have lite : Budget (linear (F := F)) := by intro i;unfold linear;linarith [Nat.cast_nonneg (α := ℝ) (job i).r]
  have c := paid_climb (F := F) (fun i : Active F => (job i).seed)
    (fun i => (caseOf i).reply) (fun i => (caseOf i).size)
    (fun i => widthOf (job i).u.1) (fun i => (caseOf i).trace) (fun i => (caseOf i).length_le)
  have f := (paid_fields (F := F)).pull (job (F := F))
  have q := f.snd.snd.snd.fst.seq (c.mono (U := work) (fun i => (caseOf i).climb))
  have rot := paid_orient (F := F) (fun i : Active F => (caseOf i).reply.2)
    h (fun i => (caseOf i).forward)
  have arm : Paid F (fun i : Active F => (job i).raw) (fun i => (caseOf i).arms) work :=
    (q.snd.seq rot).congr (fun i => orient_exact _ _ _ _)
  have d := paid_drawFork (fun i : Active F => (job i).u) (fun i => (job i).src)
    (fun i => (job i).dst) (fun i => (caseOf i).arms) h (fun i => (job i).levels)
    (fun i => (caseOf i).link) (fun i => (caseOf i).scan_budget) lite
    (fun i => (caseOf i).high) (fun i => (caseOf i).count)
    (fun i => (caseOf i).volume) (fun i => (caseOf i).strands)
  have t := f.snd.snd.snd.snd
  exact ((t.fst.pair (t.snd.fst.pair (t.snd.snd.pair arm))).seq d).thenFixed
    (fixed_wrap Fixed.var) h

set_option maxHeartbeats 650000 in
theorem paid : Paid F (raw (F := F)) next fee := by
  have f := paid_fields (F := F)
  refine Paid.split budget paid_signal ?_ ?_
  · have b : Budget (fun i : Live F => i.val.fee) := fun i => budget _
    refine Paid.split b (f.snd.fst.pull Subtype.val) ?_ ?_
    · exact paid_merge.congr (fun i => by rw [next,dite_eq_left i.val.property,dite_eq_left i.property])
    · exact (f.snd.snd.fst.pull (fun i : {i : Live F // i.val.same ≠ true} => i.val.val)).congr
        (fun i => by rw [next,dite_eq_left i.val.property,dite_eq_right i.property];rfl)
  · exact ((f.snd.snd.snd.snd.fst.thenFixed (fixed_wrap Fixed.var) budget).pull Subtype.val).congr
      (fun i => by rw [next,dite_eq_right i.property];rfl)

end ICase

end NR53.Ordinary.HI
