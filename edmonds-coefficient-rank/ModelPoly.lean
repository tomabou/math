import ModelMachine
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Exact dimension calculations with polynomial cost

A header expression uses only dimensions, literals, addition and repeated
addition. It is fixed before the shape is supplied. Its execution record
contains the computed integer, the number of steps and the largest counter
value, including intermediate results. In particular a polynomial bound on
a header cannot conceal an arbitrary choice of a smaller integer.

The size function remains a parameter so the closure proofs can be used
unchanged inside each subroutine. Only `Dim` admits input projections.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

structure Dim where
  r : ℕ
  c : ℕ
  n : ℕ
  w : ℕ

def Dim.size (x : Dim) := x.r + x.c + x.n + x.w

/-- No input other than the four shape parameters is inspected. -/
inductive Header : Type → Type 1
  | rows : Header Dim
  | cols : Header Dim
  | vars : Header Dim
  | bits : Header Dim
  | lit {X : Type} (n : ℕ) : Header X
  | add {X : Type} : Header X → Header X → Header X
  | mul {X : Type} : Header X → Header X → Header X

namespace Header

private def unitStep (n : ℕ) : Outcome ℕ := ⟨n,1,n⟩

/-- A product is a bounded loop, paying for a zero, the final check,
a single addition and two loop-control steps per pass. -/
private def times (a b : ℕ) :=
  Outcome.loop (.tick 0) (fun z => unitStep (z+b)) a

private theorem times_eq (a b : ℕ) : times a b = ⟨a*b,2+3*a,a*b⟩ := by
  induction a with
  | zero => simp [times,Outcome.loop,Outcome.pay,Outcome.tick]
  | succ a ih =>
    change ((times a b).follow (unitStep ((times a b).value+b))).pay 2 = _
    rw [ih]
    simp only [Outcome.follow,Outcome.pay,unitStep,Nat.succ_mul,Outcome.mk.injEq,true_and]
    omega

def run : {X : Type} → Header X → X → Outcome ℕ
  | _, .rows, x => unitStep x.r
  | _, .cols, x => unitStep x.c
  | _, .vars, x => unitStep x.n
  | _, .bits, x => unitStep x.w
  | _, .lit n, _ => ⟨n,n+1,n⟩
  | _, .add p q, x =>
    let a := run p x
    let b := run q x
    (a.follow b).follow (unitStep (a.value+b.value))
  | _, .mul p q, x =>
    let a := run p x
    let b := run q x
    (a.follow b).follow (times a.value b.value)

theorem value_le_peak {X : Type} (e : Header X) (x : X) :
    (e.run x).value ≤ (e.run x).peak := by
  cases e <;> simp [run,unitStep,Outcome.follow,times_eq]

/-- A single execution computes the score budget, grid length and capacity.
The two final pair constructions each cost one step. -/
structure Triple (X : Type) where
  scans : Header X
  grid : Header X
  cap : Header X

def Triple.run {X : Type} (t : Triple X) (x : X) : Outcome (ℕ × ℕ × ℕ) :=
  let a := t.scans.run x
  let b := t.grid.run x
  let c := t.cap.run x
  let v := ((a.follow b).follow c).follow (.tick (b.value,c.value))
  v.follow (.tick (a.value,v.value))

theorem Triple.values_le_peak {X : Type} (t : Triple X) (x : X) :
    let z := t.run x
    z.value.1 ≤ z.peak ∧ z.value.2.1 ≤ z.peak ∧ z.value.2.2 ≤ z.peak := by
  have a := t.scans.value_le_peak x
  have b := t.grid.value_le_peak x
  have c := t.cap.value_le_peak x
  simp only [Triple.run,Outcome.follow,Outcome.tick]
  omega

/-- Base-field and direct arithmetic use the first header. The binary
program supplies its input width to the second header. -/
structure Plan where
  base : Triple Dim
  binary : Triple Dim

def Plan.baseRun (e : Plan) (r c n : ℕ) := e.base.run ⟨r,c,n,0⟩

def Plan.binaryRun (e : Plan) (r c n w : ℕ) := e.binary.run ⟨r,c,n,w⟩

end Header

/-- A fixed expression computes the exact function. One polynomial
bounds its executed steps plus the maximum counter value. -/
def PBound {X : Type} (s f : X → ℕ) : Prop :=
  ∃ (e : Header X) (p : Polynomial ℕ), ∀ x,
    (e.run x).value = f x ∧ (e.run x).steps + (e.run x).peak ≤ p.eval (s x)

namespace PBound
variable {X : Type} {s f g h : X → ℕ}
open Polynomial

theorem bound (hf : PBound s f) : ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval (s x) := by
  obtain ⟨e,p,t⟩ := hf
  refine ⟨p,fun x => ?_⟩
  rw [← (t x).1]
  exact (e.value_le_peak x).trans ((Nat.le_add_left _ _).trans (t x).2)

theorem rows : PBound Dim.size Dim.r :=
  ⟨.rows,Polynomial.X + C 1,fun x => by simp [Header.run,Header.unitStep,Dim.size]; omega⟩

theorem cols : PBound Dim.size Dim.c :=
  ⟨.cols,Polynomial.X + C 1,fun x => by simp [Header.run,Header.unitStep,Dim.size]; omega⟩

theorem vars : PBound Dim.size Dim.n :=
  ⟨.vars,Polynomial.X + C 1,fun x => by simp [Header.run,Header.unitStep,Dim.size]; omega⟩

theorem bits : PBound Dim.size Dim.w :=
  ⟨.bits,Polynomial.X + C 1,fun x => by simp [Header.run,Header.unitStep,Dim.size]; omega⟩

theorem const (n : ℕ) : PBound s (fun _ => n) :=
  ⟨.lit n,C (n+1+n),fun _ => by simp [Header.run]⟩

theorem add (hf : PBound s f) (hg : PBound s g) : PBound s (fun x => f x + g x) := by
  obtain ⟨a,p,hp⟩ := hf
  obtain ⟨b,q,hq⟩ := hg
  refine ⟨a.add b,p+q+C 1,fun x => ?_⟩
  obtain ⟨av,ab⟩ := hp x
  obtain ⟨bv,bb⟩ := hq x
  have va := a.value_le_peak x
  have vb := b.value_le_peak x
  simp only [Header.run,Header.unitStep,Outcome.follow,eval_add,eval_C]
  omega

theorem mul (hf : PBound s f) (hg : PBound s g) : PBound s (fun x => f x * g x) := by
  obtain ⟨a,p,hp⟩ := hf
  obtain ⟨b,q,hq⟩ := hg
  refine ⟨a.mul b,C 4*p+q+C 2+p*q,fun x => ?_⟩
  obtain ⟨av,ab⟩ := hp x
  obtain ⟨bv,bb⟩ := hq x
  have va := a.value_le_peak x
  have vb := b.value_le_peak x
  have prod := Nat.mul_le_mul (show (a.run x).value ≤ p.eval (s x) by omega)
    (show (b.run x).value ≤ q.eval (s x) by omega)
  simp only [Header.run,Header.times_eq,Outcome.follow,eval_add,eval_mul,eval_C]
  exact ⟨congrArg₂ (· * ·) av bv,by omega⟩

theorem pow (hf : PBound s f) (n : ℕ) : PBound s (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (s := s) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem pack (hf : PBound s f) (hg : PBound s g) (hh : PBound s h) :
    ∃ (e : Header.Triple X) (p : Polynomial ℕ), ∀ x,
      (e.run x).value = (f x,g x,h x) ∧
      (e.run x).steps + (e.run x).peak ≤ p.eval (s x) := by
  obtain ⟨a,p,hp⟩ := hf
  obtain ⟨b,q,hq⟩ := hg
  obtain ⟨c,r,hr⟩ := hh
  refine ⟨⟨a,b,c⟩,p+q+r+C 2,fun x => ?_⟩
  obtain ⟨av,ab⟩ := hp x
  obtain ⟨bv,bb⟩ := hq x
  obtain ⟨cv,cb⟩ := hr x
  simp only [Header.Triple.run,Outcome.follow,Outcome.tick,eval_add,eval_C,av,bv,cv,true_and]
  omega

end PBound
end BoundedRank
