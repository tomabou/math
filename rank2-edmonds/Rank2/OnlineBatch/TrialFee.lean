import Rank2.OnlineBatch.Tariff
import Rank2.OnlineBatch.PartRows
import Rank2.Online.Ordinal

/-! The first copy of the packed panel pays for its two finite
intervals, their product and the trial headers. In particular, this
charge is incurred even if the trial stops before observing a panel. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {n m c : ℕ} {I U T : Type}
    [Fintype I] [Fintype U] [Fintype T] [DecidableEq U]

theorem outer_price (f : I ↪ Fin n × U) (l : List I) :
    AtLeast (Chunks.supply (T:=T) f l) (Fintype.card U) := by
  induction l with
  | nil => exact AtLeast.tab _
  | cons i l ih =>
    intro K _ _ h x
    have hx := ih h x
    simp only [Chunks.supply,Code.run,Run.bind_work]
    omega

variable [Address I] [Listing I] [Address U] [Listing U] [Numbered U]

@[noinline,nospecialize] def trialPart (f : I ↪ Fin n × U) (i : Fin n)
    (hi : Fintype.card I ≤ 4*width m) (hu : 0<Fintype.card U)
    (hc : fee U+8*fee I+148 ≤ c) :
    EC (Chunks.partCode (T:=Line m) f i) c (fee U+8*fee I+10) := by
  have h : AtLeast (Chunks.partCode (T:=Line m) f i)
      (max (Fintype.card U) (Fintype.card (Line m)+1)) :=
    fun g x => max_le (outer_price _ _ g x) (supply_price _ _ hu g x)
  let t := partCode (c:=c-128) f i hi hu (by omega)
  exact (t.headers (d:=128) (b:=0) (64*(Numbered.size U+2*m+1)) h
    (by rw [Numbered.size_card,line_card];omega)).mono (by omega) le_rfl

end Rank2.Online.Batch
