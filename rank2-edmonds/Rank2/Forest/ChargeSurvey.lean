import Rank2.Forest.ChargeInquiry

/-! Account for the path searches and saved records of a pass.
The logarithm comes only from the doubling levels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


theorem access_pos (f : Rates) : 0 < access f := by unfold access;omega

theorem levels_le (f : Rates) (m : ℕ) : levels m ≤ loss f m :=
  (Nat.le_add_right ..).trans (log_loss ..)

def eye (l w : ℕ) := PairScan.captureW l (4*w+3)

def paths (m l w : ℕ) :=
  m*3+(PredictionCode.tableWork m l w + PredictionCode.rowWork m w)

def survey (m n i l w : ℕ) :=
  paths m l w + (Seal.scanW m w + ((n*i*(20+4) + eye l w) +
    (20*m + (m*(2*i*(20+4) + eye l w) + (47*m*l + (m*2*(2*i)*(4*20+7) + m*eye l w))))))

theorem survey_high {M B A l : ℕ} (hm : 0 < M) (hb : 0 < B)
    (ha : 0 < A) (hl : 0 < l) :
    survey M (4*M) B l (A*B) ≤ 1000000000*A*l*(M*B) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold survey paths eye Seal.scanW PairScan.captureW Lead.work PairScan.work
    Sample.work PredictionCode.tableWork PredictionCode.rowWork
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem levels_quarter (m : ℕ) : levels m ≤ 4*root (width m) := by
  have hb : width m ≤ root (width m)^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (width m:ℝ)^((1:ℝ)/4) by positivity)
      (Nat.le_ceil _) 4
    rw [← Real.rpow_mul_natCast (by positivity),show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,
      Real.rpow_one] at h
    unfold root MM.side
    exact_mod_cast h
  apply Nat.log_lt_of_lt_pow (width_pos m).ne'
  rw [Nat.mul_comm 4,pow_mul]
  exact hb.trans_lt (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))

theorem road (f : Rates) (j : Design m n p) :
    Road.price m ≤ 144*loss f m*(j.gap*j.rate) := by
  calc
    _ ≤ 18*width m*loss f m*(4*root (width m)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (levels_le f m)) (levels_quarter m)
    _ = 72*loss f m*(width m*root (width m)) := by ring
    _ ≤ 72*loss f m*(2*j.rate) := Nat.mul_le_mul_left _ (fifth_rate j)
    _ = 144*loss f m*j.rate := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ j.terms.pos)

def desk (f : Rates) := 144 + 1000000000*access f

def common (f : Rates) (j : Design m n p) (i : ℕ) :=
  Forecast.cost m (f.charge j) +
    ((Road.price m + Seal.scanW m (f.charge j)) + (Inspection.mainW f j i +
      (20*m + Reserve.pollCost m (f.charge j) 20 i)))

theorem common_le (f : Rates) (j : Design m n p) (hi : i ≤ j.block) :
    common f j i ≤ desk f*loss f m*(j.gap*j.rate) := by
  have hw := charge_le f j
  have hn := j.left
  have hm := width_le m
  have hl := levels_le f m
  have he : common f j i = Road.price m + survey m n i (levels m) (f.charge j) := by
    rw [common,add_assoc (Road.price m),add_left_comm]
    rfl
  rw [desk,add_mul,add_mul,he]
  refine Nat.add_le_add (road f j) ?_
  calc
    _ ≤ survey (width m) (4*width m) j.block (loss f m) (access f*j.block) := by
      unfold survey paths eye Seal.scanW PairScan.captureW Lead.work PairScan.work
        Sample.work PredictionCode.tableWork PredictionCode.rowWork
      gcongr
    _ ≤ _ := (survey_high (width_pos m) j.pos (access_pos f) (loss_pos f m)).trans
      (Nat.mul_le_mul_left _ j.terms.scan)

theorem forecast (f : Rates) (j : Design m n p) :
    Forecast.cost m (f.charge j) ≤ desk f*loss f m*(j.gap*j.rate) :=
  (Nat.le_add_right ..).trans (common_le f j (Nat.zero_le _))

end Rank2.Forest.Epoch.Finance


