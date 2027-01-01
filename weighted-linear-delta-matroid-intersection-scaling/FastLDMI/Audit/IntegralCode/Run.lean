import FastLDMI.Audit.IntegralCode.Rewrite
import LDMI.Interface
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-!
The storage view of an integral cost is its signed numerator. The
denominator-one constructor below is a representation map. No operation
on two rational numbers occurs in the weight instruction definitions.
The theorem `exec_iff` transfers every event of a checked execution to
the recompiled program, with no checks inserted into that program.
-/

namespace FastLDMI.IntegralCode
open LDMI ReductionAudit

variable {K A B : Type} {L : ℕ} {z : K → Bool}

/-- The rational tag keeps the public LDMI types. The data is `b`. -/
def slot (b : ℤ) : ℚ := ⟨b,1,by decide,by simp⟩

theorem slot_num (b : ℤ) : (slot b).num = b := rfl
theorem slot_den (b : ℤ) : (slot b).den = 1 := rfl
theorem slot_int (b : ℤ) : slot b = (b : ℚ) := rfl

/-- Weight opcodes use signed integers. Halving is present for
completeness of the instruction set and is unreachable in all four
reduction stages. Field tests use the public zero-test instruction. -/
def signed [Field K] (z : K → Bool) : Ops K ℚ where
  zero := 0
  one := 1
  add := (·+·)
  sub := (·-·)
  mul := (·*·)
  isZero := z
  inv := Inv.inv
  nil := slot 0
  plus := fun a b => slot (a.num + b.num)
  minus := fun a b => slot (a.num - b.num)
  half := fun a => slot (a.num / 2)
  le := fun a b => decide (a.num ≤ b.num)

variable [Field K] [DecidableEq K]

theorem zero_eq (h : ZeroOracle z) (x : K) :
    (signed z).isZero x = (arithmetic K ℚ).isZero x :=
  Bool.eq_iff_iff.mpr ((h x).trans decide_eq_true_iff.symm)

theorem same_guard (h : ZeroOracle z) (x : K) :
    guarded (signed z) x = guarded (arithmetic K ℚ) x := by
  unfold guarded
  rw [zero_eq h]
  rfl

theorem primitive (h : ZeroOracle z) {f : A → B} {x : A}
    (a : Atom (arithmetic K ℚ) f) (v : permitted L a x) :
    (op (signed z) a).2.fire x = a.fire x := by
  cases a
  case isZero => exact congrArg (fun b => Execution.single b .isZero) (zero_eq h x)
  case wzero =>
    change Execution.single (slot 0) Event.wzero = Execution.single (0 : ℚ) Event.wzero
    rw [slot_int,Int.cast_zero]
  case plus =>
    obtain ⟨⟨i,u,_⟩,⟨j,w,_⟩,_⟩ := v
    change Execution.single (slot (x.1.num+x.2.num)) .plus =
      Execution.single (x.1+x.2) .plus
    simp only [u,w,slot_int,Rat.num_intCast,Int.cast_add]
  case minus =>
    obtain ⟨⟨i,u,_⟩,⟨j,w,_⟩,_⟩ := v
    change Execution.single (slot (x.1.num-x.2.num)) .minus =
      Execution.single (x.1-x.2) .minus
    simp only [u,w,slot_int,Rat.num_intCast,Int.cast_sub]
  case half => exact False.elim v
  case le =>
    obtain ⟨⟨i,u,_⟩,⟨j,w,_⟩⟩ := v
    change Execution.single (decide (x.1.num ≤ x.2.num)) .le =
      Execution.single (decide (x.1 ≤ x.2)) .le
    simp only [u,w,Rat.num_intCast,Int.cast_le]

  all_goals rfl

theorem allowed {f : A → B} {x : A}
    (a : Atom (arithmetic K ℚ) f) (v : permitted L a x) :
    permitted L (op (signed z) a).2 x := by
  cases a
  case wzero =>
    change Fits L (slot 0)
    exact ⟨0,rfl,by simp⟩
  case plus =>
    refine ⟨v.1,v.2.1,?_⟩
    obtain ⟨⟨i,u,_⟩,⟨j,w,_⟩,o⟩ := v
    change Fits L (slot (x.1.num+x.2.num))
    change Fits L (x.1+x.2) at o
    simpa only [u,w,slot_int,Rat.num_intCast,Int.cast_add] using o
  case minus =>
    refine ⟨v.1,v.2.1,?_⟩
    obtain ⟨⟨i,u,_⟩,⟨j,w,_⟩,o⟩ := v
    change Fits L (slot (x.1.num-x.2.num))
    change Fits L (x.1-x.2) at o
    simpa only [u,w,slot_int,Rat.num_intCast,Int.cast_sub] using o
  all_goals exact v

/-- All intermediate signed arithmetic operands and results satisfy the
same bound. In particular, the target program never executes `.half`. -/
theorem audited (h : ZeroOracle z) {f : A → B} {x : A} {r : Execution B}
    {p : Code (arithmetic K ℚ) f} (e : Annotated L p x r) :
    Annotated L (compile (signed z) p).2 x r := by
  induction p with
  | atom a =>
    rw [Annotated] at e
    simp only [compile,Annotated,Atom.fires_iff,primitive h a e.2]
    exact ⟨(Atom.fires_iff _ _ _).mp e.1,allowed a e.2⟩
  | reciprocal =>
    simp only [compile,Annotated,same_guard h]
    exact e
  | pair a b ia ib | seq a b ia ib =>
    rw [Annotated] at e
    simp only [compile,Annotated]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    exact ⟨u,v,ia hu,ib hv,rfl⟩
  | cond t a b it ia ib =>
    rw [Annotated] at e
    simp only [compile,Annotated]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    refine ⟨u,v,it hu,?_,rfl⟩
    split at hv
    next g => rw [if_pos g]; exact ia hv
    next g => rw [if_neg g]; exact ib hv
  | casesOpt t a b it ia ib | casesSum t a b it ia ib =>
    rw [Annotated] at e
    simp only [compile,Annotated]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    refine ⟨u,v,it hu,?_,rfl⟩
    cases g : u.value <;> rw [g] at hv
    · exact ia hv
    · exact ib hv
  | tab d k a ia =>
    rw [Annotated] at e
    simp only [compile,Annotated]
    obtain ⟨u,v,h,rfl⟩ := e
    exact ⟨u,v,write_mono (fun _ _ g => ia g) h,rfl⟩
  | scan d k s a b ia ib =>
    rw [Annotated] at e
    simp only [compile,Annotated]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    exact ⟨u,v,ia hu,visit_mono (fun _ _ _ g => ib g) hv,rfl⟩

theorem execute (h : ZeroOracle z) {f : A → B} {x : A} {r : Execution B}
    {p : Code (arithmetic K ℚ) f} (e : Annotated L p x r) :
    (compile (signed z) p).2.Exec x r :=
  erase (audited h e)

theorem exec_iff (h : ZeroOracle z) {f : A → B} {x : A}
    {p : Code (arithmetic K ℚ) f} (e : Safe L p x) (r : Execution B) :
    (compile (signed z) p).2.Exec x r ↔ p.Exec x r := by
  obtain ⟨s,run,_⟩ := p.total x
  constructor
  · intro q
    let d := (compile (signed z) p).2
    have t := execute h (e run)
    rw [(d.exec_iff x r).mp q,← (d.exec_iff x s).mp t]
    exact run
  exact fun u => execute h (e u)

theorem safe (h : ZeroOracle z) {f : A → B} {x : A}
    {p : Code (arithmetic K ℚ) f} (e : Safe L p x) :
    Safe L (compile (signed z) p).2 x :=
  fun ⦃v⦄ r => audited h (e ((exec_iff h e v).mp r))

end FastLDMI.IntegralCode
