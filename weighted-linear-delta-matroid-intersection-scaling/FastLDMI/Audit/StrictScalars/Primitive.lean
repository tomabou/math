import FastLDMI.Execution.Relay.Quotient
import FastLDMI.Execution.Ordinal
import LDMI.Interface

/-! A stored index is a single natural number in its axis. The encoding
facts are hypotheses about a representation, not executed conversions.
The zero test below calls the supplied one-argument oracle directly. -/

namespace FastLDMI.Audit.StrictScalars
open LDMI MM
set_option linter.unusedSectionVars false
noncomputable section

inductive Op where
  | load | store | readCell (i : ℕ) | putCell (i : ℕ)
  | compare | zeroTest | subtract | branch | literal | inverse

def observe {A : Type} (v : Pulse A) : Result A := ⟨v.val,v.time⟩

variable {I A : Type} [DecidableEq I] {x y : I} {p q : ℕ}

def offsets (p q : ℕ) : Result Bool :=
  ⟨decide (p = q),([.load,.load,.compare] : List Op).length⟩

theorem compare_ok (a : Axis I) (px : Cursor.number a x = p) (qy : Cursor.number a y = q) :
    offsets p q = observe (Pulse.equal a x y) := by
  subst p q
  simp only [offsets,observe,Pulse.equal,(Cursor.inj a).eq_iff]
  rfl

/-- Values outside the active interval need no interpretation. -/
def Stored (a : Axis I) (v : I → A) (f : ℕ → A) : Prop :=
  ∀ i, f (Cursor.number a i) = v i

def get (f : ℕ → A) (p : ℕ) : Result A :=
  ⟨f p,([.load,.load,.readCell p] : List Op).length⟩

def put (f : ℕ → A) (p : ℕ) (u : A) : Result (ℕ → A) :=
  ⟨Function.update f p u,([.load,.load,.load,.putCell p] : List Op).length⟩

variable {a : Axis I} {v : I → A} {f : ℕ → A}

theorem read_ok (w : Stored a v f) (px : Cursor.number a x = p) :
    get f p = observe (Pulse.read v x) := by
  subst p
  simp only [get,w x]
  rfl

theorem bit_ok {s : Finset I} {b : ℕ → Bool}
    (w : Stored a (fun i => decide (i ∈ s)) b) (px : Cursor.number a x = p) :
    get b p = observe (Pulse.bit s x) :=
  read_ok (a:=a) (x:=x) (v:=fun i => decide (i ∈ s)) w px

theorem put_ok (w : Stored a v f) (px : Cursor.number a x = p) (u : A) :
    Stored a (Pulse.put v x u).val (put f p u).value ∧
    (put f p u).cost = (Pulse.put v x u).time ∧
    ∀ s, s ≠ p → (put f p u).value s = f s := by
  subst p
  refine ⟨?_,rfl,fun _ h => Function.update_of_ne h _ _⟩
  intro i
  by_cases h : i = x
  · subst i
    simp only [put,Pulse.put,Function.update_self]
  · have ne : Cursor.number a i ≠ Cursor.number a x := fun t => h (Cursor.inj a t)
    simp only [put,Pulse.put,Function.update_of_ne ne,Function.update_of_ne h,w i]

variable {K : Type} [Field K] [DecidableEq K] {z : K → Bool}

def zero (z : K → Bool) (x : K) : Result Bool :=
  ⟨z x,([.load,.zeroTest] : List Op).length⟩

theorem zero_ok (h : ZeroOracle z) (x : K) :
    zero z x = observe (Pulse.fzero x) := by
  have e : z x = decide (x = 0) := Bool.eq_iff_iff.mpr ((h x).trans decide_eq_true_iff.symm)
  simp only [zero,e]
  rfl

def same (z : K → Bool) (x y : K) : Result Bool :=
  ⟨z (x-y),([.load,.load,.subtract,.zeroTest] : List Op).length⟩

theorem same_ok (h : ZeroOracle z) (x y : K) :
    same z x y = ⟨decide (x = y),4⟩ := by
  have e : z (x-y) = decide (x = y) :=
    Bool.eq_iff_iff.mpr (((h _).trans sub_eq_zero).trans decide_eq_true_iff.symm)
  simp only [same,e]
  rfl

def reciprocal (z : K → Bool) (x : K) : Result K :=
  let b := zero z x
  let tests : List Op := [.store,.load,.branch]
  if b.value then ⟨0,b.cost + tests.length + ([.literal] : List Op).length⟩
  else ⟨x⁻¹,b.cost + tests.length + ([.load,.inverse] : List Op).length⟩

theorem reciprocal_ok (h : ZeroOracle z) (x : K) :
    reciprocal z x = observe (Pulse.finv x) := by
  simp only [reciprocal,zero_ok h,observe,Pulse.finv,Pulse.bind_val,Pulse.bind_time,
    Pulse.test_val,Pulse.test_time]
  split <;> rfl

theorem inverse_legal (h : ZeroOracle z) {x : K} (b : (zero z x).value = false) : x ≠ 0 :=
  Gliding.Columns.guarded h x b

end
end FastLDMI.Audit.StrictScalars
