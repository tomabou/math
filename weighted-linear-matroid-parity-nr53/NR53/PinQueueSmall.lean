import NR53.PinQueueShadow
import NR53.PeelTraverse

/-! A small support containing its pivot is recovered from the cardinality and the sum of indices, including a singleton. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
open Front.Pile
variable {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}
open Branched
variable {b c y : Replace.Packet F} {e : ℕ}

section

def mate (j k l : ℕ) := if decide (k < 2) then j else l-j

theorem short_set (p : j ∈ s) (b : s.card < 3) :
    s = {j,mate j s.card (∑ i ∈ s, i)} := by
  by_cases u : ∃ i ∈ s, i ≠ j
  · obtain ⟨i,h,t⟩ := u
    have e : ({j,i} : Finset ℕ) ⊆ s := insert_subset p (singleton_subset_iff.mpr h)
    have k : ({j,i} : Finset ℕ).card = 2 := by simp [Ne.symm t]
    have y := eq_of_subset_of_card_le e (by omega)
    rw [← y]
    simp [mate,Ne.symm t]
  have e : s = {j} := by
    ext i
    rw [mem_singleton]
    exact ⟨fun a => of_not_not fun t => u ⟨i,a,t⟩,fun a => a.symm ▸ p⟩
  rw [e];simp [mate]

def markedSet (n : ℕ) (x : Line F) := (range n).filter fun i => x.1.2.2.2.2 i = true

variable {x : Line F}

theorem check_bound (h : Reduce.Peel.check n x = true) : (markedSet n x).card < 3 := by
  let j := Reduce.Peel.pick x n
  have e : markedSet n x ⊆ ({x.1.1,j} : Finset ℕ) := by
    intro i l
    obtain ⟨a,t⟩ := mem_filter.mp l
    have u := (Reduce.masks_ok ..).mp h ⟨i,mem_range.mp a⟩
    change x.1.2.2.2.2 i = Reduce.Duo.both x.1.1 j i at u
    by_cases g : i = j
    · simp [g]
    by_cases b : i = x.1.1
    · simp [b]
    simp [Reduce.Duo.both,store,g,b,t] at u
  have k := card_insert_le x.1.1 ({j} : Finset ℕ)
  rw [card_singleton] at k
  exact (card_le_card e).trans_lt (by omega)

end

/-! The count test and a single subtraction implement exactly the original two scans on a small group. -/
section
variable {x : Line F}

theorem pick_pair (h : markedSet n x = {x.1.1,j}) :
    Reduce.Peel.pick x n = j ∧ Reduce.Peel.check n x = true := by
  have l : j < n := mem_range.mp (mem_filter.mp (show j ∈ markedSet n x by simp [h])).1
  have p (i) (u : i < n) : Reduce.Duo.area x i = true ↔ i = x.1.1 ∨ i = j := by
    have y : i ∈ markedSet n x ↔ i = x.1.1 ∨ i = j := by simp [h]
    simpa [markedSet,u,Reduce.Duo.area] using y
  have e (k : ℕ) (b : k ≤ n) : Reduce.Peel.pick x k = if j < k then j else x.1.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change Reduce.Peel.jump x k (Reduce.Peel.pick x k) = _
      rw [Reduce.Peel.jump,ih (by omega)]
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,p k b]
      split_ifs <;> omega
  have t : Reduce.Peel.pick x n = j := by rw [e _ le_rfl,ite_eq_left l]
  refine ⟨t,?_⟩
  rw [Reduce.Peel.check,t,Reduce.masks_ok]
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [p _ i.isLt]
  by_cases c : i.val = j
  · simp [Reduce.Duo.both,store,c]
  simp [Reduce.Duo.both,store,c]

abbrev Info (F : Type) := Bool × ℕ × F
abbrev Note (F : Type) := Replace.Directive × Info F

def report (n : ℕ) (x : Line F) : Note F :=
  let j := Reduce.Peel.pick x n
  (x.1,if Reduce.Peel.check n x then (true,j,x.2 j) else (false,0,0))

theorem report_eq (h : x.1.1 ∈ markedSet n x) :
    report n x = (x.1,
      if decide ((markedSet n x).card < 3) then
        let j := mate x.1.1 (markedSet n x).card (∑ i ∈ markedSet n x, i)
        (true,j,x.2 j)
      else (false,0,0)) := by
  by_cases a : (markedSet n x).card < 3
  · obtain ⟨e,b⟩ := pick_pair (short_set h a)
    simp [report,a,b,e]
  simp [report,a,mt check_bound a]

end

/-! The packet omits the dense coefficient columns. Header handles remain identical, including every unused cell. -/
section

abbrev Book (F : Type) := ℕ × Replace.Settings × Mem (Info F)
def compact (n : ℕ) (b : Replace.Packet F) : Book F :=
  (b.1,b.2.1,tab (false,0,0) b.1 (fun k => (report n (Reduce.fetch b k)).2))

def writeNote (w : Book F) (r : Note F) : Book F :=
  (w.1+1,(w.2.1.1,store w.2.1.2 w.1 r.1),store w.2.2 w.1 r.2)

def blankBook (F : Type) [Field F] (n : ℕ) : Book F :=
  (0,(n,fun _ => (0,(fun _ => 0),0,0,fun _ => false)),fun _ => (false,0,0))

theorem compact_empty (n : ℕ) (z : Layer F) :
    compact n (start z) = blankBook F z.1.1.1 := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp only [compact,start,blankBook]
  rw [tab_out _ _ (Nat.zero_le i)]

theorem compact_add (n : ℕ) (b : Replace.Packet F) (x : Line F) :
    compact n (addLine b x) = writeNote (compact n b) (report n x) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp only [compact,writeNote,addLine]
  rcases lt_trichotomy i b.1 with h|h|h
  · rw [store_other _ _ h.ne,tab_in _ _ (Nat.lt_succ_of_lt h),tab_in _ _ h]
    simp only [Reduce.fetch,store_other _ _ h.ne]
  · subst i
    rw [store_same,tab_in _ _ (Nat.lt_succ_self _)]
    simp only [Reduce.fetch,store_same]
  rw [store_other _ _ h.ne',tab_out _ _ h,tab_out _ _ h.le]

variable [DecidableEq F] {N : X → ℕ} {W : X → Book F} {Y : X → Note F}

theorem fixed_book (c : Fixed F N) : Fixed F (fun x => blankBook F (N x)) := by
  have d := (Fixed.num (F:=F) (X:=X) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  have t := (Fixed.bit (F:=F) (X:=X) false).pair ((Fixed.num 0).pair (.lit 0))
  exact (Fixed.num 0).pair ((c.pair d.empty).pair t.empty)

theorem fixed_write (a : Fixed F W) (y : Fixed F Y) :
    Fixed F (fun x => writeNote (W x) (Y x)) :=
  (a.fst.inc (.num 1)).pair ((a.snd.fst.fst.pair (a.snd.fst.snd.put a.fst y.fst)).pair
    (a.snd.snd.put a.fst y.snd))

end

end NR53.Phys.Reader.Collect.Splitter
