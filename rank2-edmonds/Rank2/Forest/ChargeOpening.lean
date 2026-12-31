import Rank2.Forest.ChargePanel

/-! Dense starts and direct numerical improvements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def launch (m n p l w k t : ℕ) :=
  paths m l 4 +
    ((m*(2*p)*23 + ((18*width m*l*t + Seal.scanW m 4) + ((m*(m*(4*(4*20+7))) +
        (m*(8*m+16) + (m*eye l 4 + m*(2*(m*2)*(20+4) + eye l 4)))) +
        (n*(m*2)*(20+4)+eye l 4)))) + matCost (m*2) (m*2) 20) +
    (12*w+Start.emptyW m n+(k+m*7))

theorem launch_high {M L : ℕ} (hm : 0 < M) (hl : 0 < L) (k : ℕ) :
    launch M (4*M) (4*M) L M k M ≤ (1000000000+k)*L*(M*M) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold launch paths eye Seal.scanW PairScan.captureW Lead.work PairScan.work
    Sample.work PredictionCode.tableWork PredictionCode.rowWork matCost Start.emptyW width
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

def enterCoeff := 1000000000+Badge.improveW 4

theorem opening (f : Rates) (j : Design m n p) :
    Start.work m n p ≤ enterCoeff*loss f m*(j.block*j.rate) := by
  have hn := j.left
  have hp := j.right
  have hm := width_le m
  have hl := levels_le f m
  have hwm := width_mono hm
  have hlev : levels m ≤ width m := Nat.log_lt_of_lt_pow (width_pos m).ne' Nat.lt_two_pow_self
  calc
    _ = launch m n p (levels m) (width m) (Badge.improveW 4) (levels m) := rfl
    _ ≤ launch (width m) (4*width m) (4*width m) (loss f m) (width m) (Badge.improveW 4) (width m) := by
      unfold launch paths eye Seal.scanW PairScan.captureW Lead.work PairScan.work
        Sample.work PredictionCode.tableWork PredictionCode.rowWork matCost Start.emptyW
      gcongr
    _ ≤ _ := (launch_high (width_pos m) (loss_pos f m) _).trans
      (Nat.mul_le_mul_left _ j.terms.dense)

def verifyCoeff := 225*(200+Internal.cap Micro.evaluate)

theorem verification (w : ℕ) : Badge.improveW w ≤ verifyCoeff*(w+2) := by
  unfold Badge.improveW Micro.verifyW Micro.trialW Micro.readW matCost verifyCoeff
  generalize Internal.cap Micro.evaluate = k
  ring_nf
  omega

def gainCoeff (f : Rates) := (verifyCoeff*access f+7)

theorem badge (f : Rates) (j : Design m n p) :
    Badge.improveW (f.charge j)+m*7 ≤ gainCoeff f*loss f m*(j.gap*j.rate) := by
  have hb := (outer j).trans (base j)
  have hm := (width_le m).trans (base j)
  calc
    _ ≤ verifyCoeff*(access f*j.rate)+j.rate*7 :=
      Nat.add_le_add ((verification _).trans <| Nat.mul_le_mul_left _ <|
        (charge f j).trans (Nat.mul_le_mul_left _ hb)) (Nat.mul_le_mul_right _ hm)
    _ = gainCoeff f*1*(1*j.rate) := by unfold gainCoeff; ring
    _ ≤ _ := by gcongr; exact loss_pos ..; exact j.terms.pos

theorem first (f : Rates) (j : Design m n p) {s : Lane m p} (hs : s.Fits j.block) :
    Outcome.first f j s ≤ (scanCoeff f+gainCoeff f)*loss f m*(j.gap*j.rate) := by
  rw [add_mul,add_mul]
  exact Nat.add_le_add (scan f j hs) (badge f j)

end Rank2.Forest.Epoch.Finance

