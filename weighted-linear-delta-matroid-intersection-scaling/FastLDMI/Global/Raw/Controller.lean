import FastLDMI.Global.Raw.Delivery

/-! # A uniform execution on physical pages, including setup -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α : ℕ}
    {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


set_option maxHeartbeats 550000

variable {x y W k₀ r : ℕ} {δ : ℝ}
set_option maxRecDepth 3000

namespace Program

def pages (P : Program) : Family := fun K _ _ n x y =>
  let i := labels n x y
  let s := (prepareDims P.degree n x y).out
  let h := shape i (prepareDims_chosen P.positive n x y)
  let e := P.equipment K (rows i) i (size i) s.2.1 _ h
  let p := P.controller h s e
  ⟨rows i,64,Raw.Page (rows i) i K,h.vertex_pos,by decide,
    Raw.storage h.vertex_pos p,Raw.machine p⟩

/-- The cost includes the setup, continuation and the entire main routine
using the settings returned by setup. -/
def Physical (P : Program) {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  ∃ p, Family.Exec P.pages test J s p ∧ t = (prepareDims P.degree n x y).ticks + 1 + p

def PhysicallyOptimizes (P : Program) (ε : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, P.Physical test J o.1 o.2) ∧
        ∀ s t, P.Physical test J s t →
          IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
            Real.log (2 + (maxWeight J:ℝ))

theorem finish (P : Program) {K : Type} [Field K] {z : K → Bool} {test : ZeroOracle z}
    {J : IntegerInput n x y K}
    (run : ∃! o : LDMI.Result n x y × ℕ, Family.Exec P.pages test J o.1 o.2) :
    ∃! o : LDMI.Result n x y × ℕ, P.Physical test J o.1 o.2 := by
  obtain ⟨⟨v,t⟩,e,u⟩ := run
  exact ⟨(v,(prepareDims P.degree n x y).ticks+1+t),⟨t,e,rfl⟩,by
    rintro ⟨w,k⟩ ⟨a,b,c⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (u (w,a) b)
    exact Prod.ext rfl c⟩

end Program

end
end FastLDMI.Global
