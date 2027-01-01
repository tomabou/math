import FastLDMI.Main
import FastLDMI.AxisInventory

/-! # An extra scalar-width table for the four outer reduction programs

The principal theorem uses tags and indices. If offsets in a single
range are desired for the sums in the reduction language, we may
prepare the 16 scalar widths before dispatch. The corollary includes
that precomputation and the handoff in addition to the principal bill.
-/

open LDMI
namespace FastLDMI.AxisInventory
open Audit.FieldCheck Reduction

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 320000

def Supported {K : Type} [Field K] {z : K → Bool}
    (test : ZeroOracle z) (n x y : ℕ) : Prop :=
  letI := test.equality
  let d : Dimensions := ⟨n,x,y⟩
  let w := Physical.shape K n x y
  All d (fromTest test (front K n x y)) ∧
  All d (fromTest test w.prepare.code) ∧
  All d (fromTest test w.finish.code) ∧
  All d (fromTest test (back K n x y))

theorem covered {K : Type} [Field K] {z : K → Bool}
    (test : ZeroOracle z) (n x y : ℕ) : Supported test n x y := by
  letI := test.equality
  exact (complete test n x y).2

def withWidths (n x y time : ℕ) := (prepare ⟨n,x,y⟩).cost + 1 + time

theorem additional (n x y t : ℕ) (u : 4 ≤ t) :
    withWidths n x y t = t + 260 ∧ withWidths n x y t ≤ 66 * t := by
  rw [withWidths,preparation_cost]
  omega

theorem width_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      Supported test n x y ∧
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧
        withWidths n x y r.cost = r.cost + 260 ∧
        (withWidths n x y r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^
          ((5 : ℝ) / 2 + ε) * Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,p,_,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,66*C,mul_pos (by norm_num) p,?_⟩
  intro K _ z test n x y J d
  obtain ⟨e,_,_,_,_,_,f⟩ := h K z test n x y J d
  refine ⟨covered test n x y,e,?_⟩
  intro s r q
  obtain ⟨g,b,w⟩ := f s r q
  obtain ⟨u,v⟩ := additional n x y r.cost b.positive
  refine ⟨g,b,u,?_⟩
  have eq : (withWidths n x y r.cost : ℝ) ≤ 66 * (r.cost : ℝ) := by exact_mod_cast v
  rw [mul_assoc (66:ℝ),mul_assoc (66:ℝ)]
  exact eq.trans (mul_le_mul_of_nonneg_left w (by norm_num))

end FastLDMI.AxisInventory
