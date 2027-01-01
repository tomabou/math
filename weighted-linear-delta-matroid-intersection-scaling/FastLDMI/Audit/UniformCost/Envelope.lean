import FastLDMI.Global.Raw.Main

/-! # One physical estimate for all procedures satisfying a fixed cost profile

The scale witness and real coefficient do not contain a procedure.
The abstract procedure argument is quantified only after that choice. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.UniformCost
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000

set_option maxHeartbeats 550000
variable {a ε C : ℝ} {D : ℕ} {q : Arithmetic a} {f : ScaleFees}

def Fixed (P : Program) (ε C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
    (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
    (∃! o : LDMI.Result n x y × ℕ, P.Physical test J o.1 o.2) ∧
      ∀ s t, P.Physical test J s t →
        IntegerSpec J s ∧ (t:ℝ) ≤ C * (inputSize n x y:ℝ)^(5/2+ε) *
          Real.log (2 + (maxWeight J:ℝ))

theorem Fixed.optimizes {P : Program} (u : Fixed P ε C) (p : 0 < C) :
    P.PhysicallyOptimizes ε := ⟨C,p,u⟩

structure Scale (q : Arithmetic a) (f : ScaleFees) (D : ℕ) where
  degree : ℕ
  coefficient : ℝ
  profile : ∀ N, 0 < N →
    Envelope.Profile (q.common f D N) N degree coefficient (a+exponent D)

def Scale.bound (v : Scale q f D) (ε : ℝ) :=
  Global.allowance D + Envelope.constant v.degree v.coefficient (a+exponent D) ε

theorem Scale.bound_pos (v : Scale q f D) (gap : 2*(a+exponent D) < ε) :
    0 < v.bound ε :=
  add_pos_of_nonneg_of_pos (allowance_nonneg _)
    (constant_pos v.degree (v.profile 1 (by decide)).positive gap)

theorem Scale.applies (v : Scale q f D) (d : 0 < D)
    (gap : 2*(a+exponent D) < ε) (pos : 0 < ε)
    (z : Global.Kit) (installed : z.Valid f) :
    Fixed (q.program d z) ε (v.bound ε) := by
  let P := q.program d z
  let c := Envelope.constant v.degree v.coefficient (a+exponent D) ε
  intro K _ z₀ test n x y J hj
  letI := test.equality
  have ok : Guaranteed (P.pages K n x y).task J c ε :=
    Raw.delivered q installed d n x y (prepareDims_chosen d n x y) rfl
      (v.profile _ (positive _)) gap hj
  obtain ⟨run,res⟩ := ok
  refine ⟨P.finish (test:=test) run,?_⟩
  rintro o t ⟨l,b,rfl⟩
  obtain ⟨yes,cost⟩ := res o l b
  refine ⟨yes,?_⟩
  rw [Scale.bound,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (start_time P.positive n x y (maxWeight J) pos) cost

theorem uniform_kits (q : Arithmetic a) (d : 0 < D) (paid : f.Grows a)
    (gap : 2*(a+exponent D) < ε) (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Global.Kit, z.Valid f → Fixed (q.program d z) ε C := by
  obtain ⟨r,A,g⟩ := q.common_ok f d paid
  let u : Scale q f D := ⟨r,A,g⟩
  exact ⟨u.bound ε,u.bound_pos gap,u.applies d gap pos⟩

end
end FastLDMI.UniformCost
