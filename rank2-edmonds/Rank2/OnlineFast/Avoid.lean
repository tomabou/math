import Rank2.OnlineFast.Round
import Rank2.Fast.AvoidBound

/-! The two round-ups in row avoidance are both charged. A short
alphabet is detected before either round-up. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
variable {k d c n m N : ℕ}

noncomputable def packedRows (k n c : ℕ) (hm : Dyad m) (hN : Dyad N) (hd : N ≤ d) :
    Avoid d n c :=
  avoid hN.pos hd (build k d (c+1) m hm) (multi k d N hN) n

def packedEC (hk : 2 ≤ k) (n c : ℕ) (hm : Dyad m) (hN : Dyad N) (hd : N ≤ d) :
    EC (packedRows k n c hm hN hd) 1022 507 := by
  let a : EC (build k d (c+1) m hm) 1022 8 := treeRun hk d m (Nat.succ_pos _) hm (by decide)
  emit_ec [a,evalRun hk,@seekEC]

theorem packed_read (k n c : ℕ) (hm : Dyad m) (hN : Dyad N) (hd : N ≤ d) :
    AtLeast (packedRows k n c hm hN hd) N := by
  unfold packedRows avoid
  apply AtLeast.weaken (AtLeast.seq (AtLeast.none _)
    (AtLeast.seq (AtLeast.none _) (read_hit _ _ _)))
  omega

def wide (n : ℕ) := ceiling (width n)
def tall (c n : ℕ) := ceiling ((c+1)*wide n)

theorem wide_bound (n : ℕ) : wide n ≤ 2*width n :=
  (rounded (show 0 < width n by unfold width;omega)).2

theorem tall_bound (c n : ℕ) : tall c n ≤ allowance c*width n :=
  (rounded (Nat.mul_pos (Nat.succ_pos c) (dyad (width n)).pos)).2.trans
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (c+1) (wide_bound n))).trans_eq
      (by unfold allowance; ring))

noncomputable def avoidRows (k d n c : ℕ) : Avoid d n c :=
  if h : allowance c*width n ≤ d then
    packedRows k n c (dyad (width n)) (dyad ((c+1)*wide n)) ((tall_bound c n).trans h)
  else .lit false

def avoidEC (hk : 2 ≤ k) (d n c : ℕ) : EC (avoidRows k d n c) 1024 512 := by
  unfold avoidRows
  apply EC.branchD (a:=511) (b:=0)
  · intro h
    have hd := (tall_bound c n).trans h
    have hr : AtLeast (packedRows k n c (dyad (width n)) (dyad ((c+1)*wide n)) hd)
        (tall c n) := packed_read k n c _ _ hd
    have ht : (c+1)*wide n ≤ tall c n := ceiling_bound _
    have hn : width n ≤ tall c n := (ceiling_bound _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos c)).trans ht)
    refine roundEC (c:=1023) (a:=509) (width n) ?_ (AtLeast.weaken hr hn)
    intro _ m _ hm
    have hm' : Dyad m := hm ▸ dyad _
    refine roundEC (c:=1022) (a:=507) ((c+1)*m) ?_ (AtLeast.weaken hr (by rw [← hm];exact ht))
    intro _ N _ hN
    have hN' : Dyad N := hN ▸ dyad _
    have hd' : N ≤ d := by rw [← hN,← hm];exact hd
    exact (packedEC hk n c hm' hN' hd').adjust (by subst hN hm; rfl)
  · intro _
    exact EC.lit false (by decide)

end Rank2.OnlineFast
