import Rank2.OnlineBatch.ChunkStart
import Rank2.Large.Measure

/-! Numeric row concatenation. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {C U T : Type} [Address C] [Address U] [Address T]
    [Listing C] [Listing U] [Listing T] [Fintype C] [Fintype U] [Fintype T] {c : ℕ}

@[noinline, nospecialize] def render
    (hc : fee C+2*fee U+fee T+16 ≤ c := by decide) :
    EC (Measure.render (C:=C) (U:=U) (T:=T)) c (fee C+2*fee U+5) := by
  have hh : fee (Measure.Width C U) = fee C+2*fee U+4 := by
    change fee C+1+1+fee U+1+fee U+1 = _
    omega
  refine EC.mono (a:=fee (Measure.Width C U)+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=fee T+1) (fun i => EC.tab (a:=0) (fun j => ?_) (by omega)) (by omega)
  rcases i with ⟨⟨i,b⟩,u⟩|u <;> dsimp only <;> emit_ec

end Rank2.Online.Batch
