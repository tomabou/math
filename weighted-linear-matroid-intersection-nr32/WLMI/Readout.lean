import WLMI.Language.Direct

/-!
# Returning three explicit membership arrays

The answers may first be stored as up to r column labels. To make the
cost of presenting sets explicit, one final scan writes a Boolean for
every column, counting even repeated labels and empty slots.
-/
noncomputable section
namespace WLMI
open Twin Model Model.Log

variable {K : Type u} {r n : ℕ}

/-- The basis flag is absent precisely in the infeasible case. -/
abbrev Report (n : ℕ) :=
  Option (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)

def selected (b : Fin n → Bool) := Finset.univ.filter (fun e => b e = true)

def Optimal [Field K] (x : Input K r n) (y : Report n) : Prop :=
  (match y.1 with
   | none => ¬ ∃ s, Basis x.1 x.2.1 s
   | some b => Basis x.1 x.2.1 (selected b) ∧
        ∀ s, Basis x.1 x.2.1 s → wt x.2.2 s ≤ wt x.2.2 (selected b)) ∧
  Largest x.1 x.2.1 x.2.2 (selected y.2.1) ∧ FreeBest x.1 x.2.1 x.2.2 (selected y.2.2)

namespace Readout

/-- Specification only. Membership is implemented by the scan below. -/
def bits (a : Lab r n) : Fin n → Bool := fun e => decide (e ∈ picked a)
def report (y : Output r n) : Report n := (y.1.map bits,bits y.2.1,bits y.2.2)

theorem exact_set (a : Lab r n) : selected (bits a) = picked a := by
  ext e
  simp [selected,bits]

theorem optimal [Field K] {x : Input K r n} {y : Output r n}
    (h : Correct x y) : Optimal x (report y) := by
  rcases y with ⟨_|a,b,c⟩ <;>
    simpa only [Optimal,report,Option.map_some,Option.map_none,exact_set,Correct,Solution] using h

/-- An empty slot yields the sentinel n, outside the column range. -/
def index (n : ℕ) (v : Value K) : ℕ :=
  match v.maybe with
  | none => n
  | some u => u.natural

/-- Test the counter, decrement, read one cell, inspect its tag and
select the index, compare, then combine the two Boolean results. -/
def scan (v : Value K) (e : Fin n) : ℕ → Log Bool
  | 0 => step fun _ => done false
  | k+1 => step fun _ => step fun _ =>
    step fun _ => let x := v.read k
    step fun _ => let j := index n x
    step fun _ => let hit := decide (j = e.val)
    bind (scan v e k) fun b => step fun _ => done (hit || b)

theorem slot (a : Lab r n) (e : Fin n) (k : ℕ) (h : k < r) :
    index n ((labelValue (K:=K) a).read k) = e.val ↔ a ⟨k,h⟩ = some e := by
  simp only [labelValue,Value.read,dite_eq_left h]
  cases a ⟨k,h⟩ with
  | none => exact iff_of_false (ne_of_gt e.isLt) (by simp)
  | some j =>
    change j.val = e.val ↔ some j = some e
    simp [Fin.ext_iff]

theorem scan_eval (a : Lab r n) (e : Fin n) (k : ℕ) (h : k ≤ r) :
    (scan (labelValue (K:=K) a) e k).eval =
      (decide (∃ i : Fin r, i.val < k ∧ a i = some e),1+6*k) := by
  induction k with
  | zero => simp [scan,eval,addCost]
  | succ k ih =>
    have hp : (∃ i : Fin r, i.val < k+1 ∧ a i = some e) ↔
        a ⟨k,h⟩ = some e ∨ ∃ i : Fin r, i.val < k ∧ a i = some e := by
      constructor
      · rintro ⟨⟨j,hj⟩,hj',ha⟩
        change j < k+1 at hj'
        by_cases g : j = k
        · subst j; exact Or.inl ha
        · exact Or.inr ⟨⟨j,hj⟩,show j < k by omega,ha⟩
      · rintro (ha|⟨i,hi,ha⟩)
        · exact ⟨⟨k,h⟩,Nat.lt_succ_self _,ha⟩
        · exact ⟨i,by omega,ha⟩
    simp only [scan,eval_bind,ih (Nat.le_of_succ_le h),eval,addCost,Prod.mk.injEq]
    constructor
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true,decide_eq_true_eq,slot a e k h,hp]
    · omega

def write (r n : ℕ) (v : Value K) : Log (Fin n → Bool) :=
  fill n fun e => scan v e r

def price (r n : ℕ) := 1+n*(1+6*r+3)

theorem write_eval (a : Lab r n) :
    (write r n (labelValue (K:=K) a)).eval = (bits a,price r n) := by
  simp only [write,eval_fill,tableRun,scan_eval a _ r le_rfl]
  apply Prod.ext
  · funext e
    simp [bits]
  · simp [price]

/-- Read the three handles. If the basis is absent the spare scan
is performed on the second answer and its result discarded. This keeps
the printing time independent of the outcome. -/
def emit (r n : ℕ) (v : Value K) : Log (Report n) :=
  step fun _ => let o := v.fst
  step fun _ => let p := v.snd
  step fun _ => let a := p.fst
  step fun _ => let b := p.snd
  step fun _ => let q := o.maybe
  step fun _ => let u := q.getD a
  bind (write r n u) fun x =>
  bind (write r n a) fun y =>
  bind (write r n b) fun z =>
  step fun _ => let w := q.map (fun _ => x)
  step fun _ => let yz := (y,z)
  step fun _ => done (w,yz)

def time (r n : ℕ) := 9+3*price r n

theorem emit_eval (y : Output r n) :
    (emit r n (outputValue (K:=K) y)).eval = (report y,time r n) := by
  rcases y with ⟨_|a,b,c⟩ <;>
    simp only [emit,eval,eval_bind,outputValue,Value.fst,Value.snd,Value.maybe,
      Option.getD_none,Option.getD_some,write_eval,report,time,addCost] <;> congr 1 <;> omega

/-- The output charge is fixed even before the solver has been proved correct. -/
theorem emit_time (r n : ℕ) (v : Value K) :
    (emit r n v).eval.2 = time r n := by
  have hs (u : Value K) (e : Fin n) (k : ℕ) :
      (scan u e k).eval.2 = 1+6*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [scan,eval,eval_bind,addCost,ih]
      omega
  have hw (u : Value K) : (write r n u).eval.2 = price r n := by
    simp [write,eval_fill,tableRun,hs,price]
  simp only [emit,time,eval_bind,eval,addCost,hw]
  omega

theorem time_le (r n : ℕ) :
    time r n ≤ 42*max 1 n*max 1 r := by
  have hn : 1 ≤ max 1 n := le_max_left ..
  have hr : 1 ≤ max 1 r := le_max_left ..
  have he := Nat.mul_le_mul (le_max_right 1 n) (le_max_right 1 r)
  have hs := Nat.le_mul_of_pos_right (max 1 n) (show 0 < max 1 r from hr)
  unfold time price
  linarith [le_max_right 1 n]


end Readout
end WLMI
