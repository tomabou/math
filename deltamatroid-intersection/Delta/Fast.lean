module

public import Delta.FourierCost
public import Delta.Trial

/-! Discharge of the uniform product interface over an arbitrary field.
All provisional square products are still required to be expanded at the
arithmetic-program boundary. -/
@[expose] public section

namespace Delta
open Fourier
noncomputable section

def polyPrice (r : Rate) (D : ℕ) := 12000000 * r.price * (Nat.clog 2 D+2)^23

variable {F W : Type*} [Field F] {D d b ρ : ℕ} {r : Rate}

theorem valid_radix (F : Type*) [Field F] : ∃ ρ, Radix ρ ∧ (ρ : F) ≠ 0 := by
  by_cases h : ((2 : ℕ) : F) = 0
  · refine ⟨3,.inr rfl,?_⟩
    rw [show (3:ℕ) = 2+1 by rfl,Nat.cast_add,Nat.cast_one,h,zero_add]
    exact one_ne_zero
  exact ⟨2,.inl rfl,h⟩

theorem round_length (hr : Radix ρ) (hp : 0 < d) (hd : d ≤ D) :
    let s := Nat.clog ρ (d+1)
    (d < ρ^s) ∧ (ρ^s ≤ 6*d) ∧ s+1 ≤ Nat.clog 2 D + 2 := by
  intro s
  have hρ := hr.bounds
  refine ⟨Nat.le_pow_clog hρ.1 _,?_,?_⟩
  · have hs : 0 < s := Nat.clog_pos hρ.1 (by omega)
    have hh := Nat.pow_pred_clog_lt_self ρ (show 1 < d+1 by omega)
    calc
      _ = ρ^s.pred*ρ := by rw [← pow_succ,show s.pred+1 = s from Nat.succ_pred_eq_of_pos hs]
      _ ≤ d*3 := Nat.mul_le_mul (Nat.le_of_lt_succ hh) hρ.2
      _ ≤ _ := by omega
  · have hz := Nat.le_pow_clog (by decide : 1 < 2) D
    have hl : s ≤ Nat.clog 2 D + 1 := by
      refine Nat.clog_le_of_le_pow (le_trans ?_ (Nat.pow_le_pow_left hρ.1 _))
      rw [pow_succ]
      omega
    omega

theorem uniform_fast (W F : Type*) [Field F] (r : Rate) (D : ℕ) :
    Fast W F r D (polyPrice r D) := by
  constructor
  · unfold polyPrice
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  intro I J K _ _ _ Γ A B b d hb hl hi hj hk hp hd ha hc ba bc
  obtain ⟨ρ,hr,hn⟩ := valid_radix F
  let s := Nat.clog ρ (d+1)
  obtain ⟨h₁,h₂,h₃⟩ := round_length hr hp hd
  refine (product_pow hr hn hb hl s hi hj hk ha hc (fun w hw i j => (ba w hw i j).trans_lt h₁)
    (fun w hw i j => (bc w hw i j).trans_lt h₁)).weaken ?_
  calc
    _ ≤ 2000000*(Nat.clog 2 D+2)^23*(6*d)*(r.price*b*b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ _)) h₂)
    _ = _ := by unfold polyPrice; ring

def trialBound (r : Rate) (D n : ℕ) := trialCost (polyPrice r D) D n

theorem fixed_trial {E : Type} [Fintype E] [DecidableEq E] {Γ : View W F}
    {I : W → Input E F} {α : W → E → F} {q : Board E}
    (h : Loaded Γ I α q) (hn : 0 < Fintype.card E)
    (hl : 40*Fintype.card E ≤ r.limit) (hd : 32*q.size ≤ D) :
    Plan r Γ (trialBound r D (Fintype.card E)) (TrialEnd I α) :=
  trial (uniform_fast W F r D) h hn hl hd

end
end Delta
