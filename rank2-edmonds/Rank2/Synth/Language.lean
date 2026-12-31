import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Basic

/-! The finite language used by the data-independent program generator.
The syntax and satisfaction function are executable. -/
set_option autoImplicit false
namespace Rank2.Synth

inductive Tm where
  | var (i : ℕ)
  | zero
  | one
  | neg (x : Tm)
  | add (x y : Tm)
  | mul (x y : Tm)
  | inv (x : Tm)
  deriving DecidableEq, Repr

inductive Fml where
  | eq (x y : Tm)
  | yes
  | no
  | and (p q : Fml)
  | or (p q : Fml)
  | not (p : Fml)
  deriving DecidableEq, Repr

variable {K : Type} [Field K]

def Tm.eval (x : ℕ → K) : Tm → K
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .neg u => -(eval x u)
  | .add u v => eval x u + eval x v
  | .mul u v => eval x u * eval x v
  | .inv u => (eval x u)⁻¹

def Fml.eval (e : Tm → Tm → Bool) : Fml → Bool
  | .eq x y => e x y
  | .yes => true
  | .no => false
  | .and p q => eval e p && eval e q
  | .or p q => eval e p || eval e q
  | .not p => !(eval e p)

def theory [DecidableEq K] (x : ℕ → K) (u v : Tm) : Bool :=
  decide (u.eval x = v.eval x)

def Fml.holds [DecidableEq K] (x : ℕ → K) (p : Fml) : Prop :=
  p.eval (theory x) = true

namespace Fml
variable [DecidableEq K] {x : ℕ → K} {p q : Fml} {u v : Tm}

@[simp] theorem holds_eq : holds x (.eq u v) ↔ u.eval x = v.eval x := by
  simp [holds,eval,theory]

@[simp] theorem holds_and : holds x (.and p q) ↔ holds x p ∧ holds x q := by
  simp [holds,eval]

@[simp] theorem holds_or : holds x (.or p q) ↔ holds x p ∨ holds x q := by
  simp [holds,eval]

@[simp] theorem holds_not : holds x (.not p) ↔ ¬holds x p := by
  simp [holds,eval]

@[simp] theorem holds_yes (x : ℕ → K) : holds x .yes := rfl
@[simp] theorem holds_no (x : ℕ → K) : ¬holds x .no := by simp [holds,eval]

end Fml
end Rank2.Synth
