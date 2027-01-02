import NR15.Flag.RatesShape
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}

namespace Shape
variable (s : Shape N H M)
include s

theorem hull (dt : 0 < δ) :
    Hull.price δ N H Q ≤ 200000*full δ N H M k Q := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have g := gain_lower dt H (x:=H) (by omega)
  push_cast at g
  have m : (N:ℝ)*(H*H+H*Q) ≤ 2*size N H M k Q := by
    linarith only [s.base (k:=k) (Q:=Q),fee (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q)]
  unfold Hull.price Spur.price Spur.adjust Spur.amount
  push_cast
  calc
    _ ≤ L N * (gain δ H * (100000*(N:ℝ)*(H*H+H*Q)*L N^2)) := by
      have hu : 0 ≤ L N := zero_le_one.trans (rich _)
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      gcongr
    _ = 100000 * (L N^3*gain δ H) * ((N:ℝ)*(H*H+H*Q)) := by ring
    _ ≤ 100000 * (L N^3*gain δ H) * (2*size N H M k Q) :=
        mul_le_mul_of_nonneg_left m (by unfold L gain; positivity)
    _ = _ := by unfold full; ring

theorem perch (dt : 0 < δ) {m : ℕ} (p : m ≤ 4*M) :
    Perch.budget δ N H m ≤ 400000*full δ N H M k Q := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have g := gain_lower dt H (x:=H) (by omega)
  have w : (m:ℝ) ≤ 4*(M:ℝ) := by exact_mod_cast p
  push_cast at g
  unfold Perch.budget Spur.price Spur.adjust Spur.amount
  push_cast
  simp only [mul_zero,add_zero]
  calc
    _ ≤ 4*(M:ℝ) * (gain δ H * (100000*(N:ℝ)*(H*H)*L N^2)) := by
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      gcongr
    _ = 400000 * (L N^2 * gain δ H * ((N:ℝ)*H^2*M)) := by ring
    _ ≤ _ := by
      unfold full
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      have hu := rich N
      gcongr
      all_goals first | exact main | norm_num

theorem altitude (dt : 0 < δ) (h : H ≤ 2*(M*M)) :
    ((H*H:ℕ):ℝ)^(5/4+δ) ≤ (H:ℝ)^2*(2*M) * gain δ H := by
  have l : (H:ℝ) ≤ 2*((M:ℝ)*(M:ℝ)) := by exact_mod_cast h
  have e := gain_lower dt H (x:=H) (by omega)
  have y : 1 ≤ (H:ℝ) := s.plan.height
  have v : (H:ℝ)^(1/2:ℝ) ≤ 2*(M:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  rw [Real.rpow_add (by push_cast; positivity)]
  refine mul_le_mul ?_ e (by positivity) (by positivity)
  rw [Nat.cast_mul,←sq,←Real.rpow_natCast_mul (by positivity)]
  have z : ((2:ℕ):ℝ)*(5/4) = ((2:ℕ):ℝ)+(1/2) := by norm_num
  rw [z,Real.rpow_add (by linarith),Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem extra (dt : 0 < δ) :
    Tilt.allowance δ N H M ≤ 7648 * full δ N H M k Q := by
  unfold Tilt.allowance
  split
  · unfold full L size gain
    positivity
  next o =>
    have m := s.altitude dt (by omega)
    have w : (logFactor N:ℝ)^2 ≤ L N^3 :=
      (pow_le_pow_left₀ (by positivity)
        (le_trans (by simp) (logarithm (N:=N) (m:=N) (by omega))) 2).trans
        (pow_le_pow_right₀ (rich _) (by decide))
    unfold Tilt.extra NR53.Branched.Rounds.pageRate
    calc
     _ ≤ 3824*(((H:ℝ)^2*(2*M)*gain δ H)*N*L N^3) := by
       have hu : 0 ≤ L N := zero_le_one.trans (rich _)
       have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
       gcongr
     _ = 7648 * (L N^3 * gain δ H * ((N:ℝ)*H^2*M)) := by ring
     _ ≤ _ := mul_le_mul_of_nonneg_left
       (mul_le_mul_of_nonneg_left main (by unfold gain L; positivity)) (by norm_num)

theorem h_gain (dt : 0 < δ) : (H:ℝ)^δ ≤ gain δ H :=
  (Real.rpow_le_rpow (by positivity) (show (H:ℝ) ≤ ((H*H:ℕ):ℝ) by
    rw [Nat.cast_mul,←sq]; exact s.plan.H_big) dt.le).trans
    (gain_lower dt _ (by omega))

theorem slice (dt : 0 < δ) :
    ((H*H:ℕ):ℝ)*Slice.rate N ≤ 2 * full δ N H M k Q := by
  unfold Slice.rate Spur.base
  have u : (logFactor N:ℝ) ≤ L N := le_trans (by simp) (logarithm (m:=N) (by omega))
  have v : (N:ℝ)+1 ≤ 2*(N:ℝ) := by linarith [s.plan.N_one]
  push_cast
  calc
    _ ≤ (H:ℝ)*H * (2*N*L N) := by gcongr
    _ = 2*((N:ℝ)*H^2*L N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.series dt) (by norm_num)

theorem product (dt : 0 < δ) {J : ℕ} (g : J ≤ 2*H*M+k) :
    ((logFactor N:ℝ)+1)*Panel.fee δ H J N ≤ 3 * full δ N H M k Q := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have v := s.h_gain dt
  have f : (J:ℝ) ≤ 2*(H:ℝ)*M+k := by exact_mod_cast g
  have m : (H:ℝ)*J*N ≤ 3*size N H M k Q := by
    calc
      _ ≤ (H:ℝ)*(2*H*M+k)*N := by gcongr
      _ ≤ _ := by linarith only [main (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q), event (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q)]
  unfold Panel.fee
  calc
    _ ≤ L N * (3*size N H M k Q * gain δ H) := by
      have x : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt H)
      have y : 0 ≤ L N := zero_le_one.trans (rich N)
      have z : 0 ≤ size N H M k Q := by unfold size; positivity
      gcongr
    _ = 3*(L N * gain δ H * size N H M k Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reduce dt) (by norm_num)

theorem tally (dt : 0 < δ) :
    Slice.tally δ N H (2*H*M) ≤ 5 * full δ N H M k Q := by
  have a := s.product (Q:=Q) (k:=k) dt (J:=2*H*M) (by omega)
  have b := s.slice (Q:=Q) (k:=k) dt
  unfold Slice.tally
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [a,b]

theorem press (dt : 0 < δ) :
    Press.bill δ H (Pivot.size H M k) N ≤ 3000 * full δ N H M k Q := by
  unfold Press.bill
  rw [mul_assoc]
  have a := s.product (Q:=Q) (k:=k) dt (J:=Pivot.size H M k)
    (Nat.add_le_add_left (Nat.div_le_self k M) _)
  linarith only [a]

theorem thin (dt : 0 < δ) (c : 4*a+14 ≤ H) :
    Thin.Ready.Price δ N H a M k ≤ 9 * full δ N H M k Q := by
  have g := s.tally (k:=k) (Q:=Q) dt
  have j := s.pay_N (k:=k) (Q:=Q) dt
  have y := s.plan.room
  have r := s.plan.N_one
  have w := (s.base (k:=k) (Q:=Q)).trans (expand dt)
  have p := (event (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q)).trans (expand dt)
  have v : (4*(a:ℝ)+14)*k ≤ (H:ℝ)*k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
  have z := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) N)
  unfold Thin.Ready.Price Thin.budget
  push_cast
  linarith only [g,j,y,r,w,p,z]

theorem migrate (dt : 0 < δ) :
    Macro.Migrate.cost N H ≤ 2 * full δ N H M k Q := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have v : (H:ℝ)*H+1 ≤ 2*(H:ℝ)^2 := by linarith [s.plan.height2]
  unfold Macro.Migrate.cost
  calc
    _ ≤ (N:ℝ)*(2*(H:ℝ)^2) * L N := by gcongr
    _ = 2*((N:ℝ)*H^2*L N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.series dt) (by norm_num)

theorem tidy (dt : 0 < δ) :
    Tidy.bill δ N H M Q ≤ 200010*full δ N H M k Q := by
  unfold Tidy.bill
  linarith only [s.tally (Q:=Q) (k:=k) dt,s.hull (Q:=Q) (k:=k) dt]

theorem bill (dt : 0 < δ) :
    Refit.bill δ N H M ≤ 307648 * full δ N H M k Q := by
  unfold Refit.bill
  linarith only [s.release (Q:=Q) (k:=k) dt,s.extra (Q:=Q) (k:=k) dt]

theorem price (dt : 0 < δ) {m : ℕ} (h : m ≤ 4*M) :
    Refit.price δ N H m ≤ 400008 * full δ N H M k Q := by
  unfold Refit.price
  linarith only [s.setup (Q:=Q) (k:=k) dt,s.perch (Q:=Q) (k:=k) dt h]

theorem expense (dt : 0 < δ) :
    Refit.expense δ N H M ≤ 707656 * full δ N H M k Q := by
  unfold Refit.expense
  linarith only [s.bill (Q:=Q) (k:=k) dt,s.price (Q:=Q) (k:=k) dt (m:=4*M) le_rfl]

theorem rail (dt : 0 < δ) :
    Rail.charge δ N H M ≤ 707672 * full δ N H M k Q := by
  unfold Rail.charge
  linarith only [s.expense (Q:=Q) (k:=k) dt,s.setup (Q:=Q) (k:=k) dt]

theorem station (dt : 0 < δ) :
    Macro.charge δ N H M Q ≤ 507674 * full δ N H M k Q := by
  unfold Macro.charge
  linarith only [s.bill (Q:=Q) (k:=k) dt,s.setup (Q:=Q) (k:=k) dt,s.tidy (Q:=Q) (k:=k) dt]

theorem road (dt : 0 < δ) :
    Slice.price δ N H M ≤ 400005 * full δ N H M k Q := by
  unfold Slice.price
  linarith only [s.tally (Q:=Q) (k:=k) dt,s.perch (Q:=Q) (k:=k) dt (m:=M) (by omega)]

theorem read (dt : 0 < δ) :
    (N:ℝ)+((H*H:ℕ):ℝ)*Slice.rate N ≤ 3 * full δ N H M k Q := by
  linarith only [s.slice (Q:=Q) (k:=k) dt,s.pay_N (Q:=Q) (k:=k) dt]

theorem budget (dt : 0 < δ) :
    Pivot.budget δ N H M ≤ 400005 * full δ N H M k Q := by
  apply max_le (s.road dt)
  exact (s.read (Q:=Q) (k:=k) dt).trans (mul_le_mul_of_nonneg_right (by norm_num) full_nn)

theorem pivot (dt : 0 < δ) (h : 4*a+14 ≤ H) :
    Pivot.price δ N H a M Q k ≤ 200010 * full δ N H M k Q := by
  refine max_le (max_le (s.tidy dt) ?_) (max_le ?_ ?_)
  · exact (s.thin (Q:=Q) dt h).trans (mul_le_mul_of_nonneg_right (by norm_num) full_nn)
  · exact (s.read (Q:=Q) (k:=k) dt).trans (mul_le_mul_of_nonneg_right (by norm_num) full_nn)
  exact (s.press (Q:=Q) dt).trans (mul_le_mul_of_nonneg_right (by norm_num) full_nn)

end Shape
end NR15.Flag.StaticCost
