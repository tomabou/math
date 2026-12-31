import Rank2.OnlineTower.Seed
import Rank2.OnlineExtension.Tower

/-! One quadratic-level scalar instruction expands into a fixed number
of lower-level instructions.  In particular, division is norm inversion
in the preceding field, not inversion by a scan or by exponentiation in
the large field. The two coordinates are evaluated independently. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

namespace Scalar
open QuadraticAlgebra

/-- Room for both coordinates, their operands and the control overhead. -/
def tariff : ℕ := 4096

variable {a b : K} [Fact (∀ x : K, x^2 ≠ a+b*x)] [DecidableEq K]

abbrev Pair (K : Type) := Run K × Run K

def get (x : QuadraticAlgebra K a b) : Pair K := (.step x.re 4,.step x.im 4)

def finish (a b : K) (x : Pair K) : Run (QuadraticAlgebra K a b) :=
  ⟨⟨x.1.val,x.2.val⟩,x.1.work+x.2.work+8,max x.1.peak x.2.peak⟩

/-- Each gate pays the base arithmetic charge, including the test in
division, and an allowance for both input and result registers. -/
def gate (o : Arith) (x y : Run K) : Run K :=
  ⟨o.eval x.val y.val,x.work+y.work+8+o.cost,max x.peak y.peak⟩

local infixl:65 " +₁ " => gate Arith.add
local infixl:65 " -₁ " => gate Arith.sub
local infixl:70 " *₁ " => gate Arith.mul
local infixl:70 " /₁ " => gate Arith.div

def amplify (a b : K) (x y : Pair K) : Pair K :=
  (x.1 *₁ y.1 +₁ .step a 4 *₁ x.2 *₁ y.2,
   x.1 *₁ y.2 +₁ x.2 *₁ y.1 +₁ .step b 4 *₁ x.2 *₁ y.2)

def reciprocal (a b : K) (x : Pair K) : Pair K :=
  let D := x.1 *₁ x.1 +₁ .step b 4 *₁ x.1 *₁ x.2 -₁ .step a 4 *₁ x.2 *₁ x.2
  let r := .step 1 4 /₁ D
  (r *₁ (x.1 +₁ .step b 4 *₁ x.2), r *₁ (.step 0 4 -₁ x.2))

def binary (x y : QuadraticAlgebra K a b) (o : Arith) : Run (QuadraticAlgebra K a b) :=
  let u := get x
  let v := get y
  finish a b <| match o with
    | .add => (u.1 +₁ v.1,u.2 +₁ v.2)
    | .sub => (u.1 -₁ v.1,u.2 -₁ v.2)
    | .mul => amplify a b u v
    | .div => amplify a b u (reciprocal a b v)

def inverse (x : QuadraticAlgebra K a b) : Run (QuadraticAlgebra K a b) :=
  finish a b (reciprocal a b (get x))

def literal (a b : K) (one : Bool) : Run (QuadraticAlgebra K a b) :=
  finish a b (.step (if one then 1 else 0) 4,.step 0 4)

def equal (x y : QuadraticAlgebra K a b) : Run Bool :=
  let r := (get x).1 -₁ (get y).1
  let s := (get x).2 -₁ (get y).2
  ⟨decide (r.val = 0 ∧ s.val = 0),r.work+s.work+24,max r.peak s.peak⟩

theorem division (x y : K) : Arith.div.eval x y = x/y := by
  by_cases hy : y = 0 <;> simp [Arith.eval,hy]

omit [Fact (∀ x : K, x^2 ≠ a+b*x)] in
theorem inverse_ok (x : QuadraticAlgebra K a b) :
    (inverse x).Meets x⁻¹ tariff 0 := by
  refine ⟨?_,?_,le_rfl⟩
  · ext <;>
      simp only [inverse,finish,reciprocal,get,gate,Run.step,Arith.eval,
        one_div,zero_sub,inv_def,norm_def,re_smul,im_smul,smul_eq_mul,re_star,im_star] <;>
      split <;> simp_all
  · simp [inverse,finish,reciprocal,get,gate,Run.step,Arith.cost,tariff]

theorem binary_ok (x y : QuadraticAlgebra K a b) (o : Arith) :
    (binary x y o).Meets (o.eval x y) tariff 0 := by
  refine ⟨?_,?_,?_⟩
  · cases o with
    | add | sub | mul => rfl
    | div =>
      rw [division,div_eq_mul_inv,← (inverse_ok y).1]
      rfl
  · cases o <;>
      simp [binary,finish,amplify,reciprocal,get,gate,Run.step,Arith.cost,tariff]
  · cases o <;> exact le_rfl

omit [DecidableEq K] in
theorem literal_ok (a b : K) (one : Bool) :
    (literal a b one).Meets (if one then 1 else 0) tariff 0 := by
  cases one <;> exact ⟨rfl,by simp [literal,finish,Run.step,tariff],le_rfl⟩

omit [Fact (∀ x : K, x^2 ≠ a+b*x)] in
theorem equal_ok (x y : QuadraticAlgebra K a b) :
    (equal x y).Meets (decide (x = y)) tariff 0 := by
  refine ⟨?_,?_,le_rfl⟩
  · simp [equal,get,gate,Run.step,Arith.eval,sub_eq_zero,QuadraticAlgebra.ext_iff]
  · simp [equal,get,gate,Run.step,Arith.cost,tariff]

/-- A bill for the complete scalar instruction set.  This premise is
passed to the cost conversion at every step, including over fields
which are themselves quadratic extensions. -/
structure Rates (a b : K) [Fact (∀ x : K, x^2 ≠ a+b*x)] (c : ℕ) : Prop where
  constant : ∀ t, (literal a b t).Meets (if t then 1 else 0) c 0
  inv : ∀ x : QuadraticAlgebra K a b, (inverse x).Meets x⁻¹ c 0
  op : ∀ (x y : QuadraticAlgebra K a b) (o : Arith),
    (binary x y o).Meets (o.eval x y) c 0
  test : ∀ x y : QuadraticAlgebra K a b, (equal x y).Meets (decide (x = y)) c 0

theorem rates (a b : K) [Fact (∀ x : K, x^2 ≠ a+b*x)] : Rates a b tariff :=
  ⟨literal_ok _ _,inverse_ok,binary_ok,equal_ok⟩

end Scalar
end Rank2.OnlineTower
