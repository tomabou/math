import Rank2.Eliminate.Project

/-! Conjunctions accumulated along a branch of a Boolean formula.
An arbitrary number of nonzero requirements is combined into one product. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

structure System where
  eqs : List U
  avoid : U

namespace System
def initial : System := ⟨[],.const .one⟩
def require (s : System) (b : Bool) (f : U) : System :=
  if b then ⟨f::s.eqs,s.avoid⟩ else ⟨s.eqs,s.avoid.mul f⟩
def finish (s : System) : Fml := eliminate s.avoid (mass s.eqs) s.eqs

variable {K : Type} [Field K]
def Sat (s : System) (x : ℕ → K) (z : K) :=
  common x z s.eqs ∧ (s.avoid.poly x).eval z ≠ 0

@[simp] theorem start (x : ℕ → K) (z : K) : initial.Sat x z := by
  simp [Sat,initial,Tm.eval]

@[simp] theorem yes (s : System) (f : U) (x : ℕ → K) (z : K) :
    (s.require true f).Sat x z ↔ s.Sat x z ∧ (f.poly x).eval z = 0 := by
  simp only [Sat,require,↓reduceIte,common_cons]
  tauto

@[simp] theorem no (s : System) (f : U) (x : ℕ → K) (z : K) :
    (s.require false f).Sat x z ↔ s.Sat x z ∧ (f.poly x).eval z ≠ 0 := by
  simp [require,Sat,Polynomial.eval_mul,and_assoc]

theorem finish_ok [DecidableEq K] [IsAlgClosed K] (x : ℕ → K) (s : System) :
    s.finish.holds x ↔ ∃ z, s.Sat x z :=
  eliminate_ok x s.avoid _ _ le_rfl

end System

def prepend {α : Type} (z : α) (x : ℕ → α) : ℕ → α
  | 0 => z
  | i+1 => x i

end Rank2.Synth.Eliminate
