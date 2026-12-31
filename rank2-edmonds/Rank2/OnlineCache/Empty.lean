import Rank2.OnlineCache.Ledger
import Rank2.Auto.Emit

/-! The initial panels physically enumerate the empty column set.
No geometric information about the starting forest is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Forest.Epoch.Start

@[macro_inline] def emptyCols [Fintype I] [Address I] [Listing I] [Address J]
    {v : Finset J} (h : v.card=0) (A : Wire)
    (hi : Listing.fee I ≤ 32) (hc : 128 ≤ c) :
    EC (Code.matrix (A:=A) (fun (_:I) (_:v) => Code.lit false)) c 33 := by
  rw [Finset.card_eq_zero.mp h]
  exact (EC.tab (a:=2) (fun _ => EC.tab (a:=0)
    (fun _ => EC.lit false (by omega)) (show 0+1+1 ≤ c by omega))
      (by omega)).mono le_rfl (by omega)

variable {Y : Berth m p}

@[macro_inline] def emptyEC (A : Wire) (r : EntranceLog n Y) (hc : 128 ≤ c) :
    EC (empty A r) c 160 := by
  have he : (Cup.main (lane r).Y (lane r).e).card = 0 :=
    Nat.eq_zero_of_le_zero ((Cup.main_size ..).trans (by simp [lane];exact Fintype.card_fin 0))
  have hf : (Cup.cols (lane r).r).card = 0 :=
    Nat.eq_zero_of_le_zero ((Cup.size _).trans (by simp [lane];exact Fintype.card_fin 0))
  have hl : Listing.fee (Line m) ≤ 32 := by change 3 ≤ 32;decide
  have hp : Listing.fee (Fin n) ≤ 32 := by change 1 ≤ 32;decide
  let w := (emptyCols he A hp hc).pair (emptyCols he A hl hc)
  let t := (emptyCols hf A hl hc).pair ((EC.flag false (by omega)).pair (EC.flag false (by omega)))
  let v : EC (Code.matrix (A:=A) (fun (_:Fin 0) (_:Line m) => Code.lit false)) c 2 := by
    emit_ec
  let u : EC (Code.matrix (A:=A) (fun (_:Fin 0) (_:Fin p) => Code.lit false)) c 2 := by
    emit_ec
  exact (v.pair (u.pair (w.pair t))).mono le_rfl (by decide)

end Rank2.OnlineCache
