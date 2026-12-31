import Rank2.Forest.ChargeAlarm

/-! Dense recovery at a boundary, and strip recovery plus thin
activation immediately following a displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


variable {K : Type} [Field K] {s : Lane m p} {Q : Scene m p}
    {o : Visit s.Y} {e : Departure s} {g : Gauge K} {x y : Fin m → K}
    {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}

def rest (m p l : ℕ) :=
  Rebuild.prepareW m p + (Rebuild.price m p m + m*StripTest.cost p 4) +
    (m*Challenge.bill p 4 + Rebuild.price m p m + 4*l*(p*23))

theorem rest_high {M L : ℕ} (hm : 0 < M) (hl : 0 < L) :
    rest M (4*M) (6*L*M) ≤ 10000000*L*(M*M) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold rest Rebuild.prepareW Rebuild.price StripTest.cost StripTest.testW
    Challenge.bill Draft.work matCost
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem limit (f : Rates) (m : ℕ) : Rebuild.limit m ≤ 6*loss f m*width m := by
  have hm := width_le m
  have hl := (log_m m).trans (log_loss f m)
  calc
    _ ≤ 5*width m*loss f m+width m*loss f m :=
      Nat.add_le_add ((Nat.mul_le_mul_left _ hm).trans (Nat.le_mul_of_pos_right _ (loss_pos ..)))
        (Nat.mul_le_mul hm hl)
    _ = _ := by ring

theorem rest_le (f : Rates) (j : Design m n p) :
    rest m p (Rebuild.limit m) ≤ fee f m 10000000 (j.block*j.rate) := by
  have hm := width_le m
  have hp := j.right
  have hl := limit f m
  refine reduce (elevate (le_trans ?_ (rest_high (width_pos m) (loss_pos f m)))) j.terms.dense
  unfold rest Rebuild.prepareW Rebuild.price StripTest.cost StripTest.testW
    Challenge.bill Draft.work matCost
  gcongr

def resetCoeff (f : Rates) := 10000000+alarmCoeff f

theorem replace (T : Assets f d m p) (j : Design m n p) :
    Link.replaceW T ≤ fee f m (resetCoeff f) (j.block*j.rate) := by
  have hh := activate T j (width_pos m) j.right (screen_dense f m)
  refine le_trans (b := rest m p (Rebuild.limit m)+
    (Rebuild.wakeW m p p 4 T.refill + Draft.shapeW m 4))
    ?_ (plus (rest_le f j) (reduce hh j.terms.dense))
  unfold rest Link.replaceW Rebuild.boundaryW
  omega

theorem outer_count {Y : Memory m p} (J : Journal Y) :
    Fintype.card J.outer ≤ J.size := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_card (show J.outer ⊆ J.processed from Finset.subset_union_right)).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem probe_fee (f : Rates) (j : Design m n p) (t : ℕ) :
    t*StripTest.cost p 4 ≤ fee f m 40000 (t*j.rate) := by
  have hp := j.right.trans (Nat.mul_le_mul_left _ (base j))
  unfold StripTest.cost StripTest.testW
  refine lower f m ?_
  calc
    _ ≤ t*(2*(4*j.rate)*(648*(4+3)+4+1)) := by gcongr
    _ ≤ _ := by ring_nf;omega

theorem narrow_read (f : Rates) (hh : Budget j e Q)
    (hi : i ≤ k*drop s.Y Q.Y) :
    f.costAt j i ≤ fee f m ((8+k)*f.c) (drop s.Y Q.Y*j.rate) := by
  have hg := hh.gap
  exact expand (lower f m (fetch f j i))
    ((Nat.add_le_add hg hi).trans_eq (add_mul ..).symm)

def wakeCoeff (f : Rates) := ((8+2)*f.c+40000)+8*alarmCoeff f

theorem wake (T : Assets f d m p) (hh : Budget j e Q) :
    Link.wakeW T j e ≤ fee f m (wakeCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hr := (outer_count e.flight.ledger).trans hh.records
  have hk := (StripTest.region_size e.flight.ledger.test).trans (Nat.mul_le_mul_left _ hr)
  have hn : j.block ≤ 4*j.block := Nat.le_mul_of_pos_left _ (by decide)
  have hw := activate T j j.pos hn (screen_charge f j)
  exact plus (plus (narrow_read f hh hk) (fits (probe_fee f j _) hr))
    (expand (reduce hw j.terms.scan) hh.gap)

end Rank2.Forest.Epoch.Finance

