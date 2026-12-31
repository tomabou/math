import Rank2.OnlineFast.Multi
import Rank2.OnlineLocal.Range
import Rank2.Fast.Hit

/-! Round-up with a paid index loop. The fast scan is lazy even when
the logical reference ranges over a long list. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
variable {k n m c a : ℕ} {A B : Wire}

def ceiling (n : ℕ) := (schedule 2 n).val.2

theorem ceiling_is (n : ℕ) : ceiling n = 2^depth 2 n := by
  unfold ceiling
  exact (congrArg Prod.snd (schedule_eq 2 n)).trans (span_pow 2 _)

theorem dyad (n : ℕ) : Dyad (ceiling n) := ⟨_,ceiling_is n⟩

theorem rounded (hn : 0 < n) : n ≤ ceiling n ∧ ceiling n ≤ 2*n := by
  rw [ceiling_is,← span_pow]
  exact depth_bounds (by decide) hn

theorem ceiling_bound (n : ℕ) : n ≤ ceiling n :=
  (Nat.eq_zero_or_pos n).elim (fun h => by omega) (fun hn => (rounded hn).1)

@[macro_inline] def roundEC {p : Code A B} (n : ℕ)
    (e : ∀ t m, 2^t=m → ceiling n=m → EC p c a) (hp : AtLeast p n) :
    EC p (c+1) (a+2) :=
  EC.prepareEq (fun _ => schedule 2 n) (schedule_eq 2 n) (schedule_work 2 n)
    (schedule_peak 2 n) (fun v hv => by
      have h : (schedule 2 n).val = v := (schedule_eq 2 n).trans hv.symm
      have hj : ceiling n = v.2 := congrArg Prod.snd h
      exact e v.1 v.2 (by rw [← h];exact (ceiling_is n).symm) hj) hp

def seekEC (r : Fin n) (hc : 32 ≤ c) : EC (seek r) c 8 :=
  OnlineLocal.rangeLoop n (P:=fun l => EC (Fast.scan r l) c 8)
    (fun _ => by rw [Fast.scan]; emit_ec)
    (fun _ _ ih => by
      rw [Fast.scan]
      emit_ec [ih ()])

def treeRun (hk : 2 ≤ k) (d m : ℕ) (hc : 0 < c) (hm : Dyad m) (ha : 512 ≤ a) :
    EC (build k d c m hm) a 8 :=
  (buildEC k d c hk hc m hm).mono ha le_rfl

def evalRun (hk : 2 ≤ k) (d n : ℕ) (hn : Dyad n) (ha : 512 ≤ a) :
    EC (multi k d n hn) a 192 :=
  (multiEC hk d n hn).mono ha le_rfl

theorem read_hit {d : ℕ} (hn : 0<n) (hd : n ≤ d) (q : Down d n) :
    AtLeast (hit hn hd q) n := by
  unfold hit sample fetch
  apply AtLeast.weaken (AtLeast.seq
    (AtLeast.pair (AtLeast.none _) (AtLeast.pair (AtLeast.tab _) (AtLeast.none _)))
    (AtLeast.none _))
  rw [Fintype.card_fin]
  omega

end Rank2.OnlineFast
