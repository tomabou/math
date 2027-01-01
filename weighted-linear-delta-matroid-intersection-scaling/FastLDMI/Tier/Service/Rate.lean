import FastLDMI.Tier.Service.Meter

/-! # An explicit bound for the common solver coefficient -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

def base (B C ε : ℝ) := B+C+MM.Schur.factor B C ε

def rate (B C ε : ℝ) (N : ℕ) :=
  2000000*(1+TimeSplit.factor (base B C ε) ε N)*(bits N+2)^2

theorem envelope (b : 0 ≤ B) (c : 0 ≤ C) :
    B ≤ base B C ε ∧ C ≤ base B C ε ∧
      MM.Schur.factor B C ε ≤ base B C ε := by
  have z : 0 ≤ MM.Schur.factor B C ε := by unfold MM.Schur.factor; positivity
  unfold base
  exact ⟨by linarith,by linarith,by linarith⟩

theorem cap {a t : ℝ} (z : a ≤ t) (u : 0 ≤ a) (e : 0 ≤ ε) (h : k ≤ N) :
    TimeSplit.factor a ε k ≤ TimeSplit.factor t ε N := by
  apply Nat.ceil_mono
  exact mul_le_mul z (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) e)
    (by positivity) (u.trans z)

theorem currency (b : 0 ≤ B) (c : 0 ≤ C) (e : 0 ≤ ε) (N : ℕ) :
    Currency B C ε N (rate B C ε N) := by
  let F := base B C ε
  have f : 0 ≤ MM.Schur.factor B C ε := by unfold MM.Schur.factor; positivity
  obtain ⟨b₀,c₀,f₀⟩ := envelope (ε:=ε) b c
  have y := cap b₀ b e (le_refl N)
  have z := cap c₀ c e (le_refl N)
  constructor
  · unfold rate; positivity
  · intro n h
    have q := Odd.bits_mono h
    have t := cap c₀ c e h
    calc
      _ ≤ Sweep.charge F ε N + 2048 := by
        unfold Sweep.charge Sweep.unit TimeSplit.rate TimeSplit.fee
        gcongr
      _ ≤ _ := by
        unfold Sweep.charge Sweep.unit TimeSplit.rate TimeSplit.fee rate F
        ring_nf
        omega
  · exact (cap f₀ f e (le_refl N)).trans (by unfold rate; ring_nf; omega)
  · calc
      _ ≤ Odd.service F F ε N := by
        unfold Odd.service Odd.tariff Odd.layer TimeSplit.fee
        gcongr
      _ ≤ _ := by
        unfold Odd.service Odd.tariff Odd.layer TimeSplit.fee rate F
        ring_nf
        omega
  calc
    _ ≤ (bits N+1)*(1000+4*TimeSplit.fee F ε N) := by unfold TimeSplit.fee; gcongr
    _ ≤ _ := by unfold TimeSplit.fee rate F; ring_nf; omega

theorem Currency.raise (x : Currency B C ε N c) (t : c ≤ y) : Currency B C ε N y :=
  ⟨x.positive.trans_le t,fun _ p => (x.sweep _ p).trans t,x.pivot.trans t,x.odd.trans t,
    x.normalize.trans t⟩


end
end FastLDMI.Tier.Service
