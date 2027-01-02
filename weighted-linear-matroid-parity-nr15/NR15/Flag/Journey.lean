import NR15.Flag.Individual
import NR53.DelayLoop
import NR53.Magnitude

/-! The final unbuffered phase. The loop fuel is a deterministic
function of the input dimensions. Actual costs are charged only on the
active iterations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Snapshot
open Consent Finset Tail
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {n h b : ℕ}

structure Shape (t : Digit.Stage F) (h n b : ℕ) : Prop where
  rank : t.rows ≤ h*h
  span : t.pairs + h*h ≤ n
  wide : h ≤ b*b
  tight : b ≤ h

structure Starts (t : Digit.Stage F) (s : Digit.Frame F) (h n b : ℕ) : Prop where
  shape : Shape t h n b
  trimmed : Trimmed t s n
  few : (t.read s).live.card ≤ b
  trace : ∃ C, Prefix t.array.matrix t.charge t.first (t.read s) C

def active (t : Digit.Stage F) (s : Digit.Frame F) : Bool :=
  decide (0 < (t.read s).live.card)

def advance (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  if active t s then step d t s h else s

def spent (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  if active t s then units d t s h else 0

def drive (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h j : ℕ) :=
  (fun x => advance d t x h)^[j] s

def fuel (t : Digit.Stage F) (h : ℕ) := 50000*h*logFactor t.rows+1
def close (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  drive d t s h (fuel t h)

theorem Shape.pos (w : Shape t h n b) : 0 < h := by
  have k := t.bounds
  have z := w.rank
  by_contra! y
  interval_cases h
  omega

theorem Shape.solid (w : Shape t h n b) : 0 < b := by
  have k := w.pos
  have z := w.wide
  by_contra! y
  interval_cases b
  omega

theorem step_eq (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h j : ℕ) :
    drive d t s h (j+1) = advance d t (drive d t s h j) h :=
  Function.iterate_succ_apply' .. 

variable (d : 0 < δ) (u : Starts t s h n b)
include u

theorem Starts.next :
    Starts t (advance d t s h) h n b ∧ ∃ C g,
      Debit t.array.matrix t.charge h 0 0 (t.read s) (t.read (advance d t s h)) C g ∧
      spent d t s h = g + h*C.special := by
  unfold advance spent
  split
  next z =>
    have p : 0 < (t.read s).live.card := of_decide_eq_true z
    have a := u.shape
    obtain ⟨x,l⟩ := u.trimmed.progress p d a.rank a.span
    obtain ⟨C,g,q,y⟩ := u.trimmed.audit d p a.rank a.span
    obtain ⟨_,k⟩ := u.trace
    exact ⟨⟨a,x,(card_le_card l).trans u.few,_,Tail.chain k q.trace⟩,_,_,q,y⟩
  exact ⟨u,_,_,Debit.empty u.trimmed.prepared.valid,by simp [Counts.zero]⟩

theorem Starts.path (j : ℕ) :
    Starts t (drive d t s h j) h n b ∧ ∃ C g,
      Debit t.array.matrix t.charge h 0 0 (t.read s) (t.read (drive d t s h j)) C g ∧
      ∑ i ∈ range j, spent d t (drive d t s h i) h = g + h*C.special := by
  induction j with
  | zero => exact ⟨u,_,_,Debit.empty u.trimmed.prepared.valid,by simp [Counts.zero]⟩
  | succ j ih =>
    obtain ⟨x,C,g,p,q⟩ := ih
    obtain ⟨v,D,m,a,z⟩ := x.next d
    rw [step_eq,sum_range_succ,q,z]
    exact ⟨v,_,_,p.join a,by simp only [Counts.append];ring⟩

theorem Starts.initial : pending (t.read s) ≤ 3*h := by
  rcases Nat.eq_zero_or_pos (t.read s).live.card with l|l
  · have q := card_eq_zero.mp l
    have k : (t.read s).dual.live = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      have o := u.trimmed.prepared.valid.odd i (Prices.mem_live.mp h).ne'
      change ((t.read s).live ∩ (t.read s).dual.side i).card % 2 = 1 at o; have k : ((t.read s).live ∩ (t.read s).dual.side i).card ≤ (t.read s).live.card := card_le_card inter_subset_left; omega
    rw [pending,Consent.vertices,k,l,card_empty]
    have := u.shape.pos
    omega
  exact (u.trimmed.pending l).trans (Nat.mul_le_mul_left _ (u.few.trans u.shape.tight))

theorem Starts.bound (j : ℕ) :
    ∑ i ∈ range j, spent d t (drive d t s h i) h < fuel t h := by
  obtain ⟨_,C,g,v,y⟩ := u.path d j
  rw [y]
  obtain ⟨B,w⟩ := u.trace
  have b := v.width_bound w u.shape.pos u.shape.rank t.full t.gap rfl t.vertices
  have r := ((Tail.chain w v.trace).w6 t.full t.gap rfl t.vertices).2.1
  have z : C.special ≤ 96*logFactor t.rows :=
    (Nat.le_add_left _ _).trans r
  have k : pending (t.read s) ≤ 3*t.rows := by
    rcases Nat.eq_zero_or_pos (t.read s).live.card with l|l
    · have q := card_eq_zero.mp l
      have m : (t.read s).dual.live = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i h
        have o := u.trimmed.prepared.valid.odd i (Prices.mem_live.mp h).ne'
        change ((t.read s).live ∩ (t.read s).dual.side i).card % 2 = 1 at o; have k : ((t.read s).live ∩ (t.read s).dual.side i).card ≤ (t.read s).live.card := card_le_card inter_subset_left; omega
      rw [pending,Consent.vertices,m,l,card_empty]
      have := t.bounds
      omega
    exact (u.trimmed.pending l).trans (Nat.mul_le_mul_left _ (Cost.card_le_rows _))
  have p := (tickets_bound h _).trans (Nat.mul_le_mul_left _ (log_three k))
  have f := Nat.le_mul_of_pos_right h (logFactor_pos t.rows)
  have c := Nat.mul_le_mul_left h z
  simp only [fund,Nat.zero_mul,Nat.add_zero] at b
  change g ≤ pending (t.read s) + Tail.tickets h (pending (t.read s)) + 15000*h*logFactor t.rows at b
  unfold fuel
  nlinarith only [b,c,p,u.initial,f,Nat.zero_le (h*logFactor t.rows)]

theorem Starts.positive (j : ℕ) (k : active t (drive d t s h j) = true) :
    j ≤ ∑ i ∈ range j, spent d t (drive d t s h i) h := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have x : active t (drive d t s h j) = true := by
      rw [step_eq,advance] at k
      split at k
      · assumption
      exact k
    rw [sum_range_succ]
    apply Nat.add_le_add (ih x)
    rw [spent,ite_eq_left x,units]
    split
    · exact Nat.succ_pos _
    split
    · exact u.shape.pos
    exact Nat.succ_pos _

theorem Starts.finished : Trimmed t (close d t s h) n ∧
    (t.read (close d t s h)).live = ∅ ∧
    ∃ C, Prefix t.array.matrix t.charge (t.read s) (t.read (close d t s h)) C := by
  obtain ⟨w,C,g,v,_⟩ := u.path d (fuel t h)
  refine ⟨w.trimmed,?_,C,v.trace⟩
  apply Finset.card_eq_zero.mp
  by_contra! y
  have a : active t (drive d t s h (fuel t h)) = true :=
    decide_eq_true (Nat.pos_of_ne_zero y)
  exact (u.bound d _).not_ge (u.positive d _ a)

end NR15.Flag.Station

