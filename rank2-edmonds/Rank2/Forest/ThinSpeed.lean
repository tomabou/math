import Rank2.Forest.ThinSolver
import Rank2.Gauss

/-! An asymptotic consequence of the blocked elimination program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Elim Code Run

variable {I J : Type} [Fintype I] [Fintype J] {n j C w H : ℕ} {s D : ℝ}

def Speed (e : ℝ) : Prop :=
  ∃ (C : ℕ) (D : ℝ), 0 < D ∧ ∀ n : ℕ, 0 < n →
    ∀ (I J : Type) [Fintype I] [Fintype J], Fintype.card I ≤ n →
      ∃ (p : Solve I J) (w : ℕ), Gauss p w (8*n) (C*(8*n)) ∧
        (w:ℝ) ≤ D*((Fintype.card J:ℝ)+n)*(n:ℝ)^e

theorem effort_bound (hn : 0 < n) (hs : 2 ≤ s) (hd : 0 < D)
    (hw : (w:ℝ) ≤ D*(n:ℝ)^s) :
    (effort j n w:ℝ) ≤ (2*(80+D)+8)*((j:ℝ)+n)*(n:ℝ)^(s-1) := by
  have hl : panelW n w ≤ reduceW n w := by unfold panelW reduceW; omega
  have he : (effort j n w:ℝ) ≤ ((j/n:ℕ)+2:ℝ)*reduceW n w + (j:ℝ)*(8*n) := by
    unfold effort
    push_cast
    linarith [show (panelW n w:ℝ) ≤ reduceW n w by exact_mod_cast hl]
  have hu : (reduceW n w:ℝ) ≤ (80+D)*(n:ℝ)*(n:ℝ)^(s-1) := by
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
    (show (0:ℝ) ≤ (80+D)*(n:ℝ)^(s-1) by positivity)
  have hj := mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ j by positivity)
  linarith [show (0:ℝ) ≤ n*(n:ℝ)^(s-1) by positivity]

theorem speed (hs : 2 ≤ s) (he : SpeedElim s) : Speed (s-1) := by
  obtain ⟨C,D,hd,hh⟩ := he
  refine ⟨C,2*(80+D*2^s)+8,by positivity,?_⟩
  intro n hn I J _ _ hi
  classical
  let L := D*(2:ℝ)^s
  let w := ⌊L*(n:ℝ)^s⌋₊
  have aux (S : Finset J) :
      ∃ p : Solve I S, S.card ≤ 2*n → Gauss p w (8*n) (C*(8*n)) := by
    by_cases ha : S.card ≤ 2*n
    · obtain ⟨q,k,hq,hk⟩ := hh (2*n) (by omega) I S (by omega) (by simpa using ha)
      rw [show 4*(2*n) = 8*n by omega] at hq
      have hk' : k ≤ w := Nat.le_floor (by
        rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at hk
        exact hk)
      refine ⟨q,?_⟩
      intro _ K _ _ g b M hm
      obtain ⟨r,P,hp,hv⟩ := hq K g b M hm
      exact ⟨r,P,hp.weaken hk' le_rfl,hv⟩
    · exact ⟨.pair (.number 0) (matrix fun _ _ => .lit false),fun h => (ha h).elim⟩
  choose q hq using aux
  have hl : 0 < L := by unfold L; positivity
  exact ⟨_,_,gauss hq hn hi,effort_bound hn hs hl (Nat.floor_le (by positivity))⟩

end Rank2.Forest.Thin
