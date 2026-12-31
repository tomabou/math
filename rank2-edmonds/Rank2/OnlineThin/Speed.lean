import Rank2.OnlineThin.Solver
import Rank2.UniformElim.Verified

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {j C : ℕ} {s D ε : ℝ}

theorem effort_bound (hn : 0 < n) (hs : 2 ≤ s) (hd : 0 < D)
    (hw : (w:ℝ) ≤ D*(n:ℝ)^s) :
    (effort j n w:ℝ) ≤ (2*(160+D)+19)*((j:ℝ)+n)*(n:ℝ)^(s-1) := by
  have hl : panelW n w ≤ reduceW n w := by unfold panelW reduceW; omega
  have he : (effort j n w:ℝ) ≤ 3*((j:ℝ)+1)+((j/n:ℕ)+2:ℝ)*reduceW n w + (j:ℝ)*(16*n) := by
    unfold effort
    push_cast
    linarith [show (panelW n w:ℝ) ≤ reduceW n w by exact_mod_cast hl]
  have hu : (reduceW n w:ℝ) ≤ (160+D)*(n:ℝ)*(n:ℝ)^(s-1) := by
    have hpow : (n:ℝ)^s = (n:ℝ)*(n:ℝ)^(s-1) := by
      rw [mul_comm,← Real.rpow_add_one (by positivity),sub_add_cancel]
    unfold reduceW
    push_cast
    rw [mul_assoc,← hpow]
    linarith [square_le hn hs]
  have hdiv : ((j/n:ℕ)+2:ℝ)*n ≤ 2*((j:ℝ)+n) := by
    have he : ((j/n:ℕ):ℝ)*n ≤ j := by exact_mod_cast Nat.div_mul_le_self j n
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn' : (n:ℝ) ≤ (n:ℝ)^(s-1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast hn) (show 1 ≤ s-1 by linarith)
  have hq := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ (j/n:ℕ)+2 by positivity)
  have hq' := mul_le_mul_of_nonneg_right hdiv
    (show (0:ℝ) ≤ (160+D)*(n:ℝ)^(s-1) by positivity)
  have hj := mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ j by positivity)
  have hmin : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv := mul_le_mul_of_nonneg_left (hmin.trans hn') (show (0:ℝ) ≤ (j:ℝ)+n by positivity)
  linarith [show (0:ℝ) ≤ n*(n:ℝ)^(s-1) by positivity]


theorem of_speed {B : UniformMM.Config} (hs : 2 ≤ s) (hd : 0 < D)
    (hh : UniformElim.Solves B C D s) (hn : 0 < n) (I J : Type)
    [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J] (hi : Fintype.card I ≤ n) :
    ∃ w, Gauss (solver B n I J) w (8*n) (C*(8*n)) ∧
      (w:ℝ) ≤ (2*(160+(3*D+99)*2^s)+19)*((Fintype.card J:ℝ)+n)*(n:ℝ)^(s-1) := by
  let L := (3*D+99)*(2:ℝ)^s
  let w := ⌊L*(n:ℝ)^s⌋₊
  have hq : Solves (pool B n I J) n w (C*(8*n)) := by
    intro S ha
    obtain ⟨k,hq,hk⟩ := Online.Ordinal.inverse_speed (I:=I) (J:=↥S)
      (n:=2*n) hh (by omega) hs (by omega) (by simpa using ha)
    rw [show 4*(2*n) = 8*n by omega] at hq
    have hk' : k ≤ w := Nat.le_floor (by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at hk
      exact hk)
    intro K _ _ g b M hm
    obtain ⟨r,P,hp,hv⟩ := hq K g b M hm
    exact ⟨r,P,hp.weaken hk' le_rfl,hv⟩
  have hl : 0 < L := by unfold L; positivity
  exact ⟨_,gauss hq hn hi,effort_bound hn hs hl (Nat.floor_le (by positivity))⟩

theorem speed (he : 0 < ε) :
    ∃ (B : UniformMM.Config) (C : ℕ) (D : ℝ), 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∀ (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J],
      Fintype.card I ≤ n →
      ∃ w, Gauss (solver B n I J) w (8*n) (C*(8*n)) ∧
        (w:ℝ) ≤ D*((Fintype.card J:ℝ)+n)*(n:ℝ)^(5/4+ε) := by
  obtain ⟨B,C,D,_,hd,hh⟩ := UniformElim.speed he
  rw [show 5/4+ε = 9/4+ε-1 by ring]
  exact ⟨B,C,_,by positivity,fun _ hn => of_speed (by linarith) hd hh hn⟩

end Rank2.OnlineThin

