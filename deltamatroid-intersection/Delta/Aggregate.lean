module

public import Delta.Amplify

/-! A uniform log factor and explicit bounds on setup, the recursive
trial, and the simulation of all roots. -/
@[expose] public section

namespace Delta
open SplitField Seed
noncomputable section

def width (n : ℕ) := Nat.clog 2 (2*n)
def logs (L : ℕ) := Nat.clog 2 (L+1) + 7

variable {n L t h Q : ℕ}

theorem width_pos (hn : 0 < n) : 0 < width n :=
  Nat.clog_pos (by decide) (by omega)

theorem width_bounds (hn : 0 < n) : 2*n ≤ 2^width n ∧ 2^width n ≤ 4*n := by
  have ht := width_pos hn
  have hh := Nat.pow_pred_clog_lt_self 2 (show 1 < 2*n by omega)
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  calc
    _ = 2^(width n).pred * 2 := by
      rw [← pow_succ,show (width n).pred + 1 = width n from Nat.succ_pred_eq_of_pos ht]
    _ ≤ _ := by unfold width; omega

theorem log_bounds (hl : n ≤ L) :
    width n + 1 ≤ logs L ∧ Nat.clog 2 (32*L)+2 ≤ logs L ∧ Nat.clog 2 n+1 ≤ logs L := by
  have h : Nat.clog 2 (32*L) ≤ Nat.clog 2 (L+1)+5 := by
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add,show (2:ℕ)^5 = 32 by decide]
    have := Nat.le_pow_clog (by decide : 1 < 2) (L+1)
    omega
  unfold width logs
  have := Nat.clog_mono_right 2 (show 2*n ≤ 32*L by omega)
  have := Nat.clog_mono_right 2 (show n ≤ 32*L by omega)
  omega

theorem prep_bound (hn : 0 < n) (hq : Q ≤ 4*n) (ht : t+1 ≤ h) :
    prep Q t ≤ 4000*n*n*h^6 := by
  have h₀ : 0 < h := by omega
  have hl : t ≤ h := by omega
  have hb : box t ≤ h^4 := Nat.pow_le_pow_left ht _
  have hh : h^4 ≤ h^6 := Nat.pow_le_pow_right h₀ (by decide)
  have h₁ : h^5 ≤ h^6 := Nat.pow_le_pow_right h₀ (by decide)
  have hc : labelCost t ≤ 7*h^6 := by
    unfold labelCost
    calc
      _ ≤ h*(4*h^4*h+2*h^4)+h^4 := by gcongr
      _ ≤ _ := by linarith only [hh,h₁]
  have hs : t*(50*box t*(2*t+1)) ≤ 100*h^6 := by
    calc
      _ ≤ h*(50*h^4*(2*h)) := by gcongr; omega
      _ = _ := by ring
  have hz : Q ≤ 4*n*n := hq.trans (Nat.le_mul_of_pos_right _ hn)
  have hu : Q*Q ≤ 16*n*n := (Nat.mul_le_mul hq hq).trans (le_of_eq (by ring))
  have hp : n*n ≤ n*n*h^6 := Nat.le_mul_of_pos_right _ (Nat.pow_pos h₀)
  unfold prep
  linarith only [hz,hu,hp,Nat.mul_le_mul hu hs,Nat.mul_le_mul hz hc,Nat.zero_le (n*n*h^6)]

theorem trial_bound (r : Rate) (hn : Nat.clog 2 n+1 ≤ h)
    (hd : Nat.clog 2 (32*L)+2 ≤ h) :
    trialBound r (32*L) n ≤ 2304000000000 * (r.price*n*L)*h^26 := by
  have h₁ : Nat.clog 2 (32*L)+1 ≤ h := by omega
  unfold trialBound trialCost layer fee polyPrice
  calc
    _ ≤ 6000*(12000000*r.price*h^23*(32*L)*h*h)*n*h := by gcongr
    _ = _ := by ring

theorem coded_bound (r : Rate) (hn : 0 < n) (hl : n ≤ L) :
    coded r (width n) (32*L) n ≤ 231000000000000*(r.price*n*L)*(logs L)^31 := by
  obtain ⟨ht,hd,hv⟩ := log_bounds hl
  let H := logs L
  let P := r.price*n*L
  have hH : 0 < H := Nat.succ_pos _
  have hp : 0 < P := Nat.mul_pos (Nat.mul_pos r.pos hn) (hn.trans_le hl)
  have hb : box (width n) ≤ H^4 := Nat.pow_le_pow_left ht _
  have hw : width n ≤ H := (Nat.le_succ _).trans ht
  have hu := trial_bound r hv hd
  have hh : H^5 ≤ P*H^31 := (Nat.pow_le_pow_right hH (by decide : 5 ≤ 31)).trans
    (Nat.le_mul_of_pos_left _ hp)
  change _ ≤ 231000000000000*P*H^31
  unfold coded runCost overhead
  calc
    _ ≤ (2*H^4+100*H^4*(2304000000000*P*H^26))*H := by gcongr
    _ ≤ _ := by linarith only [hh,Nat.zero_le (P*H^31)]

end
end Delta
