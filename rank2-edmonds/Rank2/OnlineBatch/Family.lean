import Rank2.OnlineBatch.Tariff
import Rank2.OnlineBatch.Dense
import Rank2.Large.Bank

/-! Transfer array labels through the batched dense and delayed updates. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {E I U : Type} [Fintype E] [Fintype I] [Fintype U]
    [Address E] [Address I] [Address U] [Listing E] [Listing I] [Listing U]
    [DecidableEq E] [DecidableEq I] [DecidableEq U] {c s : ℕ}

-- Test the first dimension before constructing any closure over the columns.
@[noinline, nospecialize] def denseAll (J : Finset E) (I : Type) [Fintype I] [Address I] [Listing I]
    (hc : 3*fee E+2*fee I+16 ≤ c := by decide) :
    EF (Dense.run Finset.univ (ordered (Finset.univ : Finset I)) J) c (1+fee I+1+1) := by
  by_cases h : Listing.empty E
  · haveI : IsEmpty E := Fintype.card_eq_zero_iff.mp ((Listing.empty_iff E).mp h)
    rw [run_empty]
    exact (EF.ret J).guardFee.mono le_rfl (by omega)
  have hp : 0 < Fintype.card E := Nat.pos_of_ne_zero (fun hh => h ((Listing.empty_iff E).mpr hh))
  refine EF'.guardFee ?_
  refine EF'.mono (c:=c-fee I+fee I) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=I) ?_ ?_
  · intro l hl
    rw [← hl]
    exact denseRun l J hp (by omega)
  rw [← Finset.card_univ,← length_ordered]
  exact run_price _ _ hp

@[macro_inline] def denseEach (l : List I) (J : Slots U (Finset E))
    (hc : 3*fee E+fee I+16 ≤ c := by decide) :
    EF' (Flow.each (fun i => Dense.run Finset.univ l (Slots.view id J i)) (Slots.view id J))
      (Slots.view id) (c+(limit (Fintype.card U)+9)+fee U) (1+fee U+1+1) := by
  let a := limit (Fintype.card U)+2+1
  have e (i : U) : EF (Dense.run Finset.univ l (Slots.view id J i)) c a :=
    EF'.pull (p:=Dense.run Finset.univ l) (v:=id) J i (fun D => denseList l D hc)
  exact (EF'.eachFrom (p:=fun i => Dense.run Finset.univ l (Slots.view id J i))
    J e (by omega)).mono (by unfold a;omega) le_rfl

@[macro_inline] def denseGroup (S T : Finset I) (J : Slots U (Finset E))
    (hc : 3*fee E+fee I+16 ≤ c := by decide) :
    EF' (Dense.group S T (Slots.view id J)) (Slots.view id)
      (c+(limit (Fintype.card U)+9)+fee U) (3*fee I+16+(1+fee U+1+1)+1) :=
  EF'.bind (view:=id) (a:=3*fee I+16) (b:=1+fee U+1+1)
    (f:=fun l => Flow.each (fun i => Dense.run Finset.univ l (Slots.view id J i)) (Slots.view id J))
    ((EF.difference (c:=fee I+4) T S le_rfl).mono (by omega) le_rfl) (fun l => denseEach l J hc)

end Rank2.Online.Batch
