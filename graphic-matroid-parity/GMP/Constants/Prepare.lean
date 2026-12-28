import GMP.Constants.Syntax

/-!
# Constructing the literal pool from zero and one

Read the digits of each fixed index from most significant to least
significant. Each digit uses two additions and two assignments. The
first addition doubles the accumulator and the second adds the digit.
At code generation time only the low digit becomes an index literal.

A frame carries the already initialized tail without copying it. The
assignment between procedures contributes one event per pool slot.
The whole initialization trace depends only on the list of indices.
-/

namespace GMP.Execution.Constants

private def doubleAdd (F : Type) (b : Bool) : Code F ℕ ℕ :=
  .observe (.bind (.idx .add .arg .arg)
    (.idx .add (.snd .arg) (.lit .index (if b then 1 else 0))))

private def numeral (F : Type) (k : ℕ) : Code F Unit ℕ :=
  Nat.binaryRec' (motive := fun _ => Code F Unit ℕ)
    (.value (.take .index (.lit .index 0)))
    (fun b _ _ p => .pipe p (doubleAdd F b)) k

private theorem numeral_bit (F : Type) (b : Bool) (k : ℕ) (h : k = 0 → b = true) :
    numeral F (Nat.bit b k) = .pipe (numeral F k) (doubleAdd F b) := by
  unfold numeral
  rw [Nat.binaryRec'_eq b k h]

private theorem numeral_clean (F : Type) (k : ℕ) : literals (numeral F k) = [] := by
  induction k using Nat.binaryRec' with
  | zero =>
    simp [numeral,literals,transfer,view,fields]
  | bit b k h ih =>
    rw [numeral_bit F b k h,literals,ih]
    cases b <;> simp [doubleAdd,literals,term,view,fields]

private theorem doubleAdd_eval (F : Type) [Field F] [DecidableEq F] (b : Bool) (k : ℕ) :
    (doubleAdd F b).eval k = (Nat.bit b k,[.arithmetic,.assign,.arithmetic]) := by
  change (k+k+(if b then 1 else 0),[Event.arithmetic,.assign,.arithmetic]) = _
  rw [← Nat.two_mul]
  cases b <;> rfl

private def digitEvents : ℕ → List Event
  | 0 => []
  | d+1 => digitEvents d ++ [.assign,.arithmetic,.assign,.arithmetic]

private theorem numeral_eval (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    (numeral F k).eval () = (k,digitEvents k.size) := by
  induction k using Nat.binaryRec' with
  | zero =>
    rw [numeral,Nat.binaryRec'_zero]
    rfl
  | bit b k h ih =>
    rw [numeral_bit F b k h,Nat.size_bit (Nat.bit_ne_zero_iff.mpr h)]
    simp only [Code.eval,join,ih,doubleAdd_eval,digitEvents]

/-- Assemble the fixed tuple directly in scalar code. -/
def loadPool (F : Type) : (ks : List ℕ) → Code F Unit (Pool ks)
  | [] => .value .arg
  | k :: ks => .pipe (loadPool F ks)
      (.input (.save .unit (.lit .unit ())) (.frame (numeral F k)))

/-- The exact chronological trace of the initializer. -/
def loadEvents : List ℕ → List Event
  | [] => []
  | k :: ks => loadEvents ks ++ .assign :: digitEvents k.size

theorem loadPool_clean (F : Type) (ks : List ℕ) :
    literals (loadPool F ks) = [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [loadPool,literals,transfer,view,fields,ih,numeral_clean,List.nil_append]

theorem loadPool_eval (F : Type) [Field F] [DecidableEq F] (ks : List ℕ) :
    (loadPool F ks).eval () = (pool ks,loadEvents ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [loadPool,Code.eval,join,ih,Transfer.run,ReadView.run,carry,numeral_eval,
      pool,loadEvents]

theorem loadEvents_length (ks : List ℕ) : (loadEvents ks).length = budget ks := by
  have digits (d : ℕ) : (digitEvents d).length = 4*d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [digitEvents,List.length_append,ih]
      change 4*d+4 = 4*(d+1)
      omega
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [loadEvents,List.length_append,List.length_cons,ih,digits]
    simp only [budget,List.map_cons,List.sum_cons]
    omega

theorem prepare (F : Type) [Field F] [DecidableEq F] (ks : List ℕ) :
    ∃ p : Code F Unit (Pool ks), literals p = [] ∧ (p.eval ()).1 = pool ks ∧
      (p.eval ()).2.length ≤ budget ks := by
  refine ⟨loadPool F ks,loadPool_clean F ks,?_⟩
  rw [loadPool_eval,← loadEvents_length]
  exact ⟨rfl,le_rfl⟩

end GMP.Execution.Constants
