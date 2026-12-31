import Rank2.OnlineBatch.Residual

/-! Applying a list of constraints. One coordinate in the pivot space
already covers the loop costs. The empty space is handled separately. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Residual
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]
    [Address E] [Address I] [Listing E] [Listing I]
    {s c : ℕ} {m : MM.Product E I (Fin s)}

def updateFee (E I : Type) [Address E] [Address I] [Listing E] [Listing I] :=
  3*fee E+fee I+32

@[macro_inline] def cacheRaw (e : EC m c 0) (hE : 0 < Fintype.card E)
    (l : List I) (J : Finset E) (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (appendRaw m l J) (c+updateFee E I) 1 :=
  descendList (P:=fun xs => ∀ H, EF (appendRaw m xs H) (c+updateFee E I) 1)
    (fun _ H => by rw [appendRaw];exact EF.ret H)
    (fun i _ next H => by
      rw [appendRaw]
      refine EF'.visit (f:=fun H' => appendRaw m _ H') (cacheAdvance e H i hc)
        (fun H' => next () H') ?_ ?_
      · exact AtLeast.weaken (Toll.finish (Toll.map (add_price m H i) (gain H))) hE
      unfold updateFee;omega) l J

@[macro_inline] def cacheAugment (e : EC m c 0) (hE : 0 < Fintype.card E)
    (S T : Finset I) (J : Finset E) (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (augment m S T J) (c+updateFee E I) (3*fee I+16+1+1) :=
  EF'.bind (view:=id) (c:=c+updateFee E I) (a:=3*fee I+16) (b:=1) (f:=fun l => appendRaw m l J)
    (EF.difference T S (by omega)) (fun l => cacheRaw e hE l J hc)

end Rank2.Online.Batch
