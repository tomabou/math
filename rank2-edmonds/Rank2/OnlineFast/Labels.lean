import Rank2.OnlineFast.Prefix
import Rank2.OnlineFast.Radix

/-! The empty instance is separate. A nonempty instance pays for
scheduling from the initial tag array alone. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Fast.Label
variable {d n m k t c : ℕ}

noncomputable def tag (k d : ℕ) (hn : 0 < n) (hm : Dyad m) (hl : n ≤ m) (t : ℕ) :
    Labels d n := label (probeAt k d hn hm hl) hn t

theorem tag_read (k d : ℕ) (hn : 0 < n) (hm : Dyad m) (hl : n ≤ m) (t : ℕ) :
    AtLeast (tag k d hn hm hl t) n := by
  unfold tag label
  apply AtLeast.weaken (AtLeast.seq
    (AtLeast.pair (AtLeast.none _) (AtLeast.tab _)) (AtLeast.none _))
  rw [Fintype.card_fin];omega

def tagEC (hk : 2 ≤ k) (d : ℕ) (hn : 0 < n) (hm : Dyad m) (hl : n ≤ m) (ht : 2^t=m) :
    EC (tag k d hn hm hl t) 1024 24 := by
  let e : EC (repeatBits (probeAt k d hn hm hl) t) 1024 1 :=
    bitEC (probeEC hk d hn hm hl) hn t m ht
  emit_ec [e]

noncomputable def groups (k d : ℕ) : (n : ℕ) → Labels d n
  | 0 => .tab fun i => .addr i
  | n+1 => tag k d (Nat.succ_pos n) (dyad _) (ceiling_bound (n+1)) (depth 2 (n+1))

theorem tag_depth (h : 2^t=m) (hc : ceiling n=m) : t=depth 2 n := by
  have he : 2^t=(2:ℕ)^depth 2 n := h.trans (hc.symm.trans (ceiling_is n))
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

def groupEC (hk : 2 ≤ k) (d : ℕ) : ∀ n, EC (groups k d n) 2048 32
  | 0 => by rw [groups];emit_ec
  | n+1 => by
    rw [groups]
    have hn := Nat.succ_pos n
    refine EC.mono (c:=1025) (a:=26) ?_ (by decide) (by decide)
    refine roundEC (c:=1024) (a:=24) (n+1) ?_ (tag_read k d hn _ _ _)
    intro t m ht hm
    have h : Dyad m := ⟨t,ht.symm⟩
    have hl : n+1 ≤ m := (ceiling_bound _).trans_eq hm
    exact (tagEC hk d hn h hl ht).adjust (by
      have hh := tag_depth ht hm
      subst hm hh
      rfl)

def groupRun (hk : 2 ≤ k) (d n : ℕ) (hc : 2048 ≤ c) :
    EC (groups k d n) c 32 := (groupEC hk d n).mono hc le_rfl

end Rank2.OnlineFast
