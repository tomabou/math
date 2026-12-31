import Rank2.Forest.ChargeSurvey

/-! Supplementary panels and their delayed complementary strips. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def panelCoeff (f : Rates) := 36*⌈f.panels+20⌉₊*MM.side 16 f.η

theorem panel (f : Rates) (j : Design m n p) :
    Bristle.capacity f.panels f.η m j.limit ≤
      panelCoeff f*loss f m*(width m*root (width j.limit)) := by
  have he : 0 < 2*width j.limit := by have := width_pos j.limit;omega
  have hm := cap j
  have hc : 2*m+2*width j.limit ≤ 18*width m := by have := width_le m;omega
  have hw : (2*m:ℝ)+2*width j.limit ≤ 18*width m := by exact_mod_cast hc
  have ht := bulk f 16 (show 2*width j.limit ≤ 16*width m by omega)
  have hq : (2*width j.limit:ℝ)^(1/4+f.η) ≤
      (2*root (width j.limit):ℝ)*(MM.side 16 f.η*loss f m) := by
    calc
      _ = ((↑(2*width j.limit):ℝ)^(1/4+f.η)) := by push_cast; rfl
      _ ≤ (root (2*width j.limit):ℝ)*MM.side (2*width j.limit) f.η := quarter he
      _ ≤ _ := by
        gcongr
        · exact_mod_cast root_mul (by decide : 0 < 2) (width j.limit)
        · exact_mod_cast ht
  have hd := f.cost
  apply Nat.ceil_le.mpr
  refine (mul_le_mul (mul_le_mul (Nat.le_ceil _) hw (by positivity) (by positivity))
    hq (by positivity) (by positivity)).trans_eq ?_
  unfold panelCoeff
  push_cast
  ring

def stripCoeff (f : Rates) := 16*⌈f.slow⌉₊*MM.side 32 f.η+4

theorem strip (f : Rates) (j : Design m n p) :
    Bristle.rate f.slow f.η j.block j.limit ≤
      stripCoeff f*loss f m*inspection j j.limit := by
  have hm := cap j
  have hw : width (4*j.limit) ≤ 4*width j.limit := by unfold width;omega
  have hs : j.block+width (4*j.limit) ≤ 4*(j.block+width j.limit) := by omega
  have hr := (root_mono hw).trans (root_mul (by decide : 0 < 4) _)
  have ht := bulk f 32 (show width (4*j.limit) ≤ 32*width m by omega)
  have ha : (j.block:ℝ)+width (4*j.limit) ≤ 4*(j.block+width j.limit:ℝ) := by exact_mod_cast hs
  have hd := f.charges.pos
  unfold Bristle.rate stripCoeff
  rw [add_mul,add_mul]
  apply Nat.add_le_add
  · apply Nat.ceil_le.mpr
    calc
      _ ≤ (⌈f.slow⌉₊:ℝ)*(4*(j.block+width j.limit:ℝ))*
          ((root (width (4*j.limit)):ℝ)*MM.side (width (4*j.limit)) f.η) :=
        mul_le_mul (mul_le_mul (Nat.le_ceil f.slow) ha (by positivity) (by positivity))
          (quarter (width_pos _)) (by positivity) (by positivity)
      _ ≤ (⌈f.slow⌉₊:ℝ)*(4*(j.block+width j.limit:ℝ))*
          ((4*root (width j.limit):ℝ)*(MM.side 32 f.η*loss f m)) := by
        gcongr
        · exact_mod_cast hr
        · exact_mod_cast ht
      _ = _ := by unfold inspection;push_cast;ring
  · exact (Nat.le_mul_of_pos_right _ (loss_pos ..)).trans
      (Nat.le_mul_of_pos_right _ (j.pos.trans_le (inspection_pos ..)))

def tableCoeff (f : Rates) := desk f + (2*panelCoeff f + 30*stripCoeff f + 32)

def scanCoeff (f : Rates) := tableCoeff f + 32 + 24

theorem table_scan (f : Rates) (j : Design m n p) {s : Lane m p} (hs : s.Fits j.block) :
    Inspection.tablesW f j (Fintype.card s.I) ≤ tableCoeff f*loss f m*(j.gap*j.rate) := by
  have hi := hs.main.trans hs.room
  have hc := common_le f j hi
  unfold Inspection.tablesW Inspection.price Inspection.work tableCoeff
  rw [add_mul,add_mul]
  cases hm : j.single with
  | true => exact hc.trans (Nat.le_add_right ..)
  | false =>
    have hp := Nat.mul_le_mul hi (panel f j)
    have hu : _ ≤ 2*panelCoeff f*loss f m*(j.gap*j.rate) :=
      hp.trans <| calc
      _ = panelCoeff f*loss f m*(width m*j.block*root (width j.limit)) := by ring
      _ ≤ panelCoeff f*loss f m*(2*(j.gap*j.rate)) :=
        Nat.mul_le_mul_left _ (medium_scan j hm)
      _ = _ := by ring
    have hw := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (width_le m)) (strip f j)
    have hr : _ ≤ 30*stripCoeff f*loss f m*(j.gap*j.rate) :=
      hw.trans <| calc
      _ = 5*stripCoeff f*loss f m*(width m*inspection j j.limit) := by ring
      _ ≤ 5*stripCoeff f*loss f m*(6*(j.gap*j.rate)) :=
        Nat.mul_le_mul_left _ (medium j hm)
      _ = _ := by ring
    have hs : ColumnSheet.price m (Fintype.card s.I) ≤ 30*loss f m*(j.gap*j.rate) := by
      unfold ColumnSheet.price
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hi).trans j.terms.scan)).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (loss_pos ..)))
    have ht : 2*m*Fintype.card s.I ≤ 2*loss f m*(j.gap*j.rate) := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul (width_le m) hi).trans j.terms.scan)).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (loss_pos ..)))
    have hw : 32*loss f m*(j.gap*j.rate) =
        30*loss f m*(j.gap*j.rate) + 2*loss f m*(j.gap*j.rate) := by ring
    simp only [Bool.false_eq_true,ite_false,Bristle.work]
    unfold common at hc
    rw [add_mul _ 32,add_mul (_*loss f m) (32*loss f m),
      add_mul _ (30*stripCoeff f),add_mul (_*loss f m) (30*stripCoeff f*loss f m)]
    omega

theorem scan (f : Rates) (j : Design m n p) {s : Lane m p} (hs : s.Fits j.block) :
    Outcome.scan f j s ≤ scanCoeff f*loss f m*(j.gap*j.rate) := by
  unfold Outcome.scan Inspection.scanW scanCoeff QueueOrder.price
  rw [add_mul,add_mul]
  have hb := (base j).trans (Nat.le_mul_of_pos_left _ j.terms.pos)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (loss_pos f m)) hb)
  rw [add_mul,add_mul,mul_right_comm 32 m]
  exact Nat.add_le_add (table_scan f j hs)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (levels_le f m))
      ((width_le m).trans ((base j).trans (Nat.le_mul_of_pos_left _ j.terms.pos))))

end Rank2.Forest.Epoch.Finance

