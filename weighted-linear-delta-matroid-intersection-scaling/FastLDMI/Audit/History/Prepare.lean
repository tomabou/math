import FastLDMI.Audit.History.Native
import FastLDMI.Global.Raw.Transfer

/-! # The two paid wrappers of the ordinary signed solver -/

open LDMI Finset
namespace FastLDMI.Audit.History
open Reduction Reduction.Physical Scaling Numeric Global
open Reduction.Padding.Edit

set_option synthInstance.maxSize 2300
set_option maxRecDepth 2700
set_option maxHeartbeats 980000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}
    {m k₀ f t : ℕ} {v : Vouchers} {k : Prices}
    {q : Global.Bank m (labels n x y) K}
    {c : Costs n x y} {P : Parity n x y K} {J : IntegerInput n x y K}

def finish (P : Parity n x y K) (b : Bits n x y) (time : ℕ) :=
  let w := shape K n x y
  Splice.duration w.prepare.code w.finish.code (1,P) b time + 5

/-- Equalities of the computed signed slots are representation lemmas.
There is no vector comparison at execution time. -/
theorem stage_equiv (r : Reduction.Physical.Stage n x y K)
    (prices : ∀ j, values P j = (c j : ℚ))
    {g : Selection n x y} :
    stage r P g t ↔ ∃ b s, r (matrix P,dim n x y,c) b s ∧
      g = decodeBits P b ∧ t = finish P b s := by
  let w := shape K n x y
  let z : Arg (X n x y K) (labels n x y) := (matrix P,dim n x y,c)
  have eq : (matrix P, Shape.dimension (t := terms n x y) (i := labels n x y) 1,
      w.priceArray 1 P) = Reduction.Signed.rational z := by
    rw [dimension_one, w.prices_one]
    exact Prod.ext rfl (Prod.ext rfl (funext prices))
  have view (b : Bits n x y) (s : ℕ) :
      Reduction.Signed.view r
        (matrix P, Shape.dimension (t := terms n x y) (i := labels n x y) 1,
          w.priceArray 1 P) b s ↔ r z b s := by
    rw [eq,Reduction.Signed.view_iff]
  unfold stage
  rw [Reduction.Signed.withOne_iff]
  constructor
  · rintro ⟨time,d,rfl⟩
    obtain ⟨b,s,run,rfl,rfl⟩ := (Splice.exec_iff ..).mp d
    exact ⟨b,s,(view b s).mp run,rfl,rfl⟩
  rintro ⟨b,s,run,rfl,rfl⟩
  refine ⟨Splice.duration w.prepare.code w.finish.code (1,P) b s,?_,rfl⟩
  exact (Splice.exec_iff ..).mpr ⟨b,s,(view b s).mpr run,rfl,rfl⟩

end FastLDMI.Audit.History
