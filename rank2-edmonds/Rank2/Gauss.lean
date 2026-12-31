import Rank2.Trim
import Rank2.FastSpec

/-! Fast elimination, obtained from the multiplication bound without
adding an elimination or a rank primitive to the cost model. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open MM

variable {s : ℝ}

theorem table (hs : Speed 1 1 1 s) : ∃ (C : ℕ) (w : ℕ → ℕ), SquareTable w C ∧
    ∀ n : ℕ, (w n : ℝ) ≤ C*(n:ℝ)^s := by
  obtain ⟨C,_,hc⟩ := hs
  refine ⟨C,fun n => ⌊(C:ℝ)*(n:ℝ)^s⌋₊,?_,fun n => Nat.floor_le (by positivity)⟩
  intro n hn I J S _ _ _ hi hj hk
  have he : side n 1 = n := by simp [side]
  have hh := hc n hn I J S
  rw [he] at hh
  obtain ⟨p,w,hp,hw⟩ := hh hi hj hk
  exact ⟨p,hp.weaken (Nat.le_floor hw) le_rfl⟩

theorem square_le {n : ℕ} (hn : 0 < n) (hs : 2 ≤ s) :
    (n:ℝ)*n ≤ (n:ℝ)^s := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simpa [pow_two] using Real.rpow_le_rpow_of_exponent_le h hs

theorem recurrence_bound {C : ℕ} {w : ℕ → ℕ} (hs : 2 < s)
    (hw : ∀ n : ℕ, (w n : ℝ) ≤ C*(n:ℝ)^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, (recurrence w t : ℝ) ≤ D * ((2:ℝ)^t)^s := by
  let y := (2:ℝ)^s
  have hy : 4 < y := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hs
    norm_num at h
    exact h
  let E := 523 + 24*(C:ℝ)
  let D := 18 + E*y/(y-4)
  have hyp : 0 < y := by linarith
  have he : 0 < E := by unfold E; positivity
  have hd : 18 ≤ D := le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))
  have step : 4*D + E*y ≤ D*y := by
    have : E*y ≤ D*(y-4) := (div_le_iff₀ (by linarith : 0 < y-4)).mp
      (le_add_of_nonneg_left (by norm_num))
    linarith
  refine ⟨D,by linarith,?_⟩
  intro t
  induction t with
  | zero => simpa [recurrence] using hd
  | succ t ih =>
    let n := 2^(t+1)
    have hn : 0 < n := by unfold n; positivity
    have hsq := square_le hn hs.le
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h1 : 1 ≤ (n:ℝ)^s := Real.one_le_rpow hn' (by linarith)
    have hpow : (n:ℝ)^s = y*((2:ℝ)^t)^s := by
      unfold n y
      rw [Nat.cast_pow, Nat.cast_ofNat,pow_succ', Real.mul_rpow (by positivity) (by positivity)]
    calc
      _ = 4*(recurrence w t:ℝ) + 520*((n:ℝ)*n) + 24*(w n:ℝ) + 3 := by
        rw [recurrence]
        push_cast
        simp [n]
      _ ≤ 4*(D*((2:ℝ)^t)^s)+E*(n:ℝ)^s := by
        unfold E
        linarith [hw n]
      _ = (4*D+E*y)*((2:ℝ)^t)^s := by rw [hpow]; ring
      _ ≤ D*y*((2:ℝ)^t)^s := mul_le_mul_of_nonneg_right step (by positivity)
      _ = D*((2:ℝ)^(t+1))^s := by
        unfold y
        rw [pow_succ', Real.mul_rpow (by positivity) (by positivity), mul_assoc]

def SpeedElim (s : ℝ) : Prop :=
  ∃ (C : ℕ) (D : ℝ), 0 < D ∧ ∀ (n : ℕ), 0 < n →
    ∀ (I J : Type) [Fintype I] [Fintype J], Fintype.card I ≤ n → Fintype.card J ≤ n →
      ∃ (p : Solve I J) (w : ℕ), Gauss p w (4*n) (C*(4*n)) ∧ (w:ℝ) ≤ D * (n:ℝ)^s

theorem speed_of_square (hs : 2 < s) (hm : Speed 1 1 1 s) : SpeedElim s := by
  obtain ⟨C,w,hc,hw⟩ := table hm
  obtain ⟨D,hD,hd⟩ := recurrence_bound hs hw
  refine ⟨C,D*(2:ℝ)^s + 416,by positivity,?_⟩
  intro n hn I J _ _ hi hj
  let t := Nat.log 2 n + 1
  have hlo : n ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hhi : 2^t ≤ 2*n := by
    unfold t
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  obtain ⟨T,ft,ht,p,hp⟩ := dyadic hc t
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le ((hi.trans hlo).trans ht.ge)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le ((hj.trans hlo).trans ht.ge)
  have hN : 2^t ≤ 4*n := by omega
  refine ⟨_,_,rectangular_correct u v (hp _ hN) (by positivity) (by omega),?_⟩
  have ht' : ((2:ℝ)^t)^s ≤ ((2:ℝ)*n)^s :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at ht'
  push_cast
  linarith [(hd t).trans (mul_le_mul_of_nonneg_left ht' hD.le), square_le hn hs.le]

end Rank2.Elim
