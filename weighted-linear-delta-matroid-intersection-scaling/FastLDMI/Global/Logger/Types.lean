import FastLDMI.Global.Logger.Link

/-! # The enriched loop invariant and its stored contents -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a b c d : ℝ} {G : MM.Kernels}

open Pulse Harvest.Code Unroll
variable {x : Slot (rows i) i K} {z : Canopy (Fin (rows i)) (Fin i) K}
    {y : TS2.Recursive.Face i K} {B : ChartMat i K} {γ : ℕ}
    {s : Store (Space i) K} {j : ℕ} {e : Fin j → Unroll.Event (Space i) K}
    {U : Finset (Space i)} 


abbrev EntryValue (i : ℕ) (K : Type) := ChartNode (rows i) i (Slot (rows i) i K)
abbrev Result (i : ℕ) (K : Type) := Answer i (EntryValue i K)
abbrev Bundle (i : ℕ) (K : Type) := Result i K × List (PairTable i K)

theorem room (i : ℕ) : 0 < rows i := by unfold rows; omega

abbrev legal (p : Bank (rows i) i K) := programs (room i) p

abbrev codes (p : Bank (rows i) i K) :=
  ((legal p).entries (room i)).program (engine p)

def Saved (p : Bank (rows i) i K) (A : First.M i K) (b : Fin i → ℤ) (s : Bundle i K) :=
  let y := s.1.2
  Scaling.support s.1.1 = y.raw.label.origin ∧ Clear p.data.M y.raw ∧
    ∃ B, History A B s.2 ∧ Complete B = Complete A ∧
      (engine p).FinishedDigit B b y ∧ y.raw.raw.seed = B

abbrev fixed (p : Bank (rows i) i K) (v : Vouchers) (k : Prices) (f : ℕ) :=
  Entries.priceBound (engine p)
    (StorageOps.cost p.n (installCost p.n) (extractCost p.n)) (readCost i+2)
    f (7*weightPrice v k)

abbrev cond (p : Bank (rows i) i K) (f : ℕ) :=
  Rate (engine p).data.M (engine p).Q p.scale f

theorem board (w : Covered p v k) :
    (legal p).Licensed (engine p) (cache p v) p.scale (weightPrice v k)
      (installCost p.n) (extractCost p.n) (readCost i) :=
  w.supply (room i) le_rfl

end
end FastLDMI.Global.Logger
