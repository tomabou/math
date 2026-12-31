import Rank2.Device.Indices.Widths
import Rank2.UniformMM.Execute
import Rank2.UniformMM.Builder

/-!
The concrete vector interpreter used by matrix multiplication and
elimination has literal, tail-checked addresses and a second kind of
wire for natural-number arithmetic. These are accounted for separately.
The maxima are mathematical instrumentation, not part of execution.
-/
set_option autoImplicit false

namespace Rank2.Device.Indices.Array
open UniformMM
variable {K : Type} {A B : UniformMM.Shape} {Y : Yield} {d b a n : ℕ}

/-- Large types are harmless when they have no values in memory.
A matrix with zero rows in particular contains no column vectors. -/
def Live (d b : ℕ) : (A : UniformMM.Shape) → A.V K → Prop
  | .num, _ | .flag, _ => True
  | .index, n => n.size ≤ b
  | .arr n S, x => n ≤ d ∧ ∀ i, Live d b S (x.get i)
  | .pair S T,x => Live d b S x.1 ∧ Live d b T x.2

def numeric : UniformMM.Shape → Bool
  | .num | .flag => false
  | .index => true
  | .arr _ S => numeric S
  | .pair S T => numeric S || numeric T

def retain (S : UniformMM.Shape) (b : ℕ) := if numeric S then b else 0

theorem retain_le (S : UniformMM.Shape) (b : ℕ) : retain S b ≤ b := by
  unfold retain
  split <;> omega

variable {x : A.V K}

theorem Live.mono (h : Live d b A x) (hb : b ≤ a) : Live d a A x := by
  induction A with
  | num | flag => trivial
  | index => exact Nat.le_trans h hb
  | arr n S ih => exact ⟨h.1,fun i => ih (h.2 i)⟩
  | pair S T hl hr => exact ⟨hl h.1,hr h.2⟩

theorem Live.drop (h : Live d b A x) (e : numeric A = false) :
    Live d 0 A x := by
  induction A with
  | num | flag => trivial
  | index => contradiction
  | arr n S ih => exact ⟨h.1,fun i => ih (h.2 i) e⟩
  | pair S T hl hr =>
    simp only [numeric,Bool.or_eq_false_iff] at e
    exact ⟨hl h.1 e.1,hr h.2 e.2⟩

theorem Live.clear (h : Live d b A x) : Live d (retain A b) A x := by
  unfold retain
  cases he : numeric A
  · exact h.drop he
  exact h

theorem Live.push {v : Vector (A.V K) n}
    (hx : Live d b A x) (hv : Live d b (.arr n A) v) (hn : n+1 ≤ d) :
    Live d b (.arr (n+1) A) (v.push x) := by
  refine ⟨hn,fun i => ?_⟩
  change Live d b A ((v.push x)[i.val])
  rw [Vector.getElem_push]
  split
  · rename_i hi
    exact hv.2 ⟨i.val,hi⟩
  exact hx

/-- Largest read extent or resulting array length in any append.
All arms of a conditional are included. -/
def reach : {A : UniformMM.Shape} → {Y : Yield} → Tape A Y → ℕ
  | _,_,.seq p q | _,_,.keep p q | _,_,.pair p q => max (reach p) (reach q)
  | _,_,.plus p q | _,_,.minus p q | _,_,.le p q | _,_,.op _ p q => max (reach p) (reach q)
  | _,_,.cond p q r => max (reach p) (max (reach q) (reach r))
  | _,_,.isZero p | _,_,.tab p => reach p
  | _,_,.fetch (n:=n) p _ => max n (reach p)
  | _,_,.snoc (n:=n) p q => max (n+1) (max (reach p) (reach q))
  | _,_,_ => 0

/-- The form of the analytical bound uses no field operations.
When a sequence passes just a matrix, its index payload is empty. -/
def budget : {A : UniformMM.Shape} → {Y : Yield} → Tape A Y → ℕ → ℕ
  | _,_,.number n,b => max b n.size
  | _,_,.seq (B:=T) p q,b => max (budget p b) (budget q (retain T (budget p b)))
  | _,_,.keep p q,b => budget q (budget p b)
  | _,_,.plus p q,b => max (budget p b) (budget q b) + 1
  | _,_,.pair p q,b | _,_,.minus p q,b | _,_,.le p q,b | _,_,.op _ p q,b
  | _,_,.snoc p q,b => max (budget p b) (budget q b)
  | _,_,.cond p q r,b => max (budget p b) (max (budget q b) (budget r b))
  | _,_,.isZero p,b | _,_,.tab p,b | _,_,.fetch p _,b => budget p b
  | _,_,_,b => b

theorem budget_ge (p : Tape A Y) (b : ℕ) : b ≤ budget p b := by
  induction p generalizing b with
  | keep _ _ u v => exact (u _).trans (v _)
  | seq _ _ u _ | pair _ _ u _ | minus _ _ u _ | le _ _ u _ | op _ _ _ u _
  | snoc _ _ u _ | cond _ _ _ u _ _ => exact (u _).trans (le_max_left ..)
  | plus _ _ u _ => exact (u _).trans ((le_max_left ..).trans (Nat.le_succ _))
  | number => exact le_max_left ..
  | fetch _ _ u | tab _ u | isZero _ u => exact u _
  | arg | fst | snd | nil | zero | one | flag => exact le_rfl

def length : Yield → ℕ
  | .one _ => 0
  | .rows n _ => n

theorem rows_le (p : Tape A Y) : length Y ≤ p.size := by
  induction p with
  | snoc p q u _ =>
    rw [Tape.size]
    exact Nat.succ_le_succ (u.trans (Nat.le_add_right ..))
  | _ => exact Nat.zero_le _

variable [Field K] [DecidableEq K]

/-- The maximum bit width actually produced at any integer source or
integer arithmetic node. Both branches are checked, including the
branch not taken. Projections, pairings and fetches only reuse values. -/
def produced (h : K → ℕ) : {A : UniformMM.Shape} → {Y : Yield} → Tape A Y → A.V K → ℕ
  | _,_,.number n,_ => n.size
  | _,_,.seq p q,x => max (produced h p x) (produced h q (p.exec h x).val)
  | _,_,.keep p q,x => max (produced h p x) (produced h q (x,(p.exec h x).val))
  | _,_,.pair p q,x | _,_,.snoc p q,x | _,_,.le p q,x | _,_,.op _ p q,x =>
      max (produced h p x) (produced h q x)
  | _,_,.plus p q,x =>
      max ((p.exec h x).val+(q.exec h x).val).size (max (produced h p x) (produced h q x))
  | _,_,.minus p q,x =>
      max ((p.exec h x).val-(q.exec h x).val).size (max (produced h p x) (produced h q x))
  | _,_,.cond p q r,x => max (produced h p x) (max (produced h q x) (produced h r x))
  | _,_,.isZero p,x | _,_,.tab p,x | _,_,.fetch p _,x => produced h p x
  | _,_,_,_ => 0

structure Checked (h : K → ℕ) (d b : ℕ) (p : Tape A Y) (x : A.V K) : Prop where
  access : reach p ≤ d
  peak : produced h p x ≤ b
  out : Live d b Y.shape (p.exec h x).val

end Rank2.Device.Indices.Array
