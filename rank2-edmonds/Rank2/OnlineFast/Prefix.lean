import Rank2.OnlineFast.Round
import Rank2.Auto.Round
import Rank2.Fast.LabelBound

/-! Each representative index is found from its high bits. The divisor
is halved once per round and already available at each scalar test. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Fast.Label
variable {d n m k t : ℕ}

def prefixEC (d m : ℕ) (j : Fin n) (he : 2^t = m) : EC (chooseEntry t d j) 512 0 := by
  let v : EC (Code.number (A:=Working d n) (High t j)) 512 0 :=
    (EC.number (A:=Working d n) (j.val/m) (by decide)).adjust (by rw [← he];rfl)
  emit_ec [v]

noncomputable def probeAt (k d : ℕ) (hn : 0 < n) (hm : Dyad m) (hl : n ≤ m) : Probe d n :=
  probe hn (hl.trans (by omega)) (OnlineFast.build k d 2 m hm) (multi k d (2*m) hm.twice)

def probeEC (hk : 2 ≤ k) (d : ℕ) (hn : 0 < n) (hm : Dyad m) (hl : n ≤ m) :
    EC (probeAt k d hn hm hl) 512 256 := by
  let e : EC (OnlineFast.build k d 2 m hm) 512 8 := buildEC k d 2 hk (by decide) m hm
  emit_ec [e,multiEC hk]

theorem touched_mask (p : Probe d n) (hn : 0 < n) (t : ℕ) : AtLeast (update p t) 1 := by
  unfold update
  apply AtLeast.weaken (AtLeast.keep (AtLeast.none _)
    (AtLeast.pair (AtLeast.none _) (AtLeast.tab _)))
  rw [Fintype.card_fin]
  omega

@[macro_inline] def updateEC {p : Probe d n} (x : EC p 512 256) (m : ℕ) (he : 2^t=m) :
    EC (update p t) 512 320 := by
  let e (j : Fin n) : EC (chooseEntry t d j) 512 0 := prefixEC d m j he
  emit_ec [x,e]

@[macro_inline] def bitEC {p : Probe d n} (x : EC p 512 256) (hn : 0 < n) (t : ℕ) :
    ∀ m, 2^t=m → EC (repeatBits p t) 1024 1 :=
  descend (P:=fun i => ∀ m, 2^i=m → EC (repeatBits p i) 1024 1)
    (fun _ _ _ => by rw [repeatBits];exact EC.arg)
    (fun i ih m h => by
      have he : 2^i=m/2 := by rw [← h,pow_succ',Nat.mul_div_cancel_left _ (by decide)]
      rw [repeatBits]
      exact (updateEC x (m/2) he).thenTail (ih () _ he) (touched_mask p hn i)
        (by decide) (by decide)) t

end Rank2.OnlineFast
