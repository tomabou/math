import Rank2.OnlineBatch.DyeFinish
import Rank2.Large.Colour

/-! The complete labeling program, including profile generation, cut
selection and both contractions. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

open Assemble

def priceCap (q : ℕ) (I E : Type) [Fintype I] [Address I] [Listing I]
    [Fintype E] [Address E] [Listing E] :=
  24*charge (colours q) I E + 8*limit (colours q) + 1024

@[noinline, nospecialize] def program (q : ℕ) (S : Finset E) (he : 0<Fintype.card E)
    (hc : priceCap q I E ≤ c := by decide) :
    EF' (Assemble.program (catalogAt (I:=I) q) q S) Partition.logical c 0 := by
  unfold priceCap at hc
  have h := hc
  unfold charge at h
  rw [Assemble.program]
  refine EF'.mount (k:=4+(3*limit (colours q)+8*fee I+13*fee E+199)+1)
    (profiles (I:=I) (c:=c/2) q S (colours q) he (by omega)) ?_
    (Toll.finish (Toll.weaken (profiles_paid S q (colours q) he)
      (by unfold colours;omega))) (by omega) (by omega)
  intro d
  refine EF'.bind (a:=4) (b:=3*limit (colours q)+8*fee I+13*fee E+199)
    (selectPair d q (by omega)) ?_
  exact fun v => finish q d (position v) (position_le v) S he (by omega)

end Rank2.Online.Batch.Dye
