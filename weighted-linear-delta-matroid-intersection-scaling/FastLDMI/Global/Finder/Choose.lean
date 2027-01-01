import FastLDMI.Global.Finder.Stripe
import FastLDMI.Parcel.Main

/-! # Metered choice of interval-multiplication width -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable 
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}

open Pulse


def quotient (M P j : ℕ) := greatest (k:=M) fun i => do
  let y ← External.scale P i.val
  Pulse.le y j

theorem quotient_val {P j : ℕ} (p : 0 < P) (e : j/P ≤ M) :
    (quotient M P j).val.val = j/P := by
  have h (i : Fin (M+1)) : ((do
      let y ← External.scale P i.val
      Pulse.le y j) : Pulse Bool).val ↔
      i ≤ (⟨j/P,Nat.lt_succ_of_le e⟩ : Fin (M+1)) := by
    simp only [bind_val,External.scale_val,Pulse.le,decide_eq_true_eq,Fin.le_def,
      Nat.le_div_iff_mul_le p,mul_comm P]
  exact congrArg Fin.val (greatest_val h)

theorem quotient_le (M P j : ℕ) : (quotient M P j).time ≤ 16+M*(10*M+5+40) := by
  unfold quotient
  exact greatest_le (n:=10*M+5) (fun i => by
    simp only [bind_time,External.scale_le,Pulse.le];omega) (r:=M) Nat.lt_two_pow_self

def capOne (x : ℕ) := do
  let b ← Pulse.lt x 1
  test b (fun _ => ref 1) (fun _ => ref x)

theorem capOne_ok (x : ℕ) : (capOne x).time = 7 ∧ (capOne x).val = max 1 x := by
  constructor
  · simp only [capOne,bind_time,Pulse.lt,test_time,ref_time,ite_self]
  simp only [capOne,bind_val,Pulse.lt,test_val,ref_val,decide_eq_true_eq]
  split <;> omega

def choose (M L n m : ℕ) := do
  let z ← External.scale L M
  let j ← Pulse.low n m
  let t ← quotient M z j
  capOne t.val

theorem choose_val (u : Box M L n m) : (choose M L n m).val = stripe M L n m := by
  change (capOne _).val = _
  rw [(capOne_ok _).2]
  change max 1 (quotient M (External.scale L M).val (min n m)).val.val = _
  rw [External.scale_val,mul_comm L M,quotient_val (Nat.mul_pos u.base u.factor) u.floorBound]
  rfl

theorem choose_le : (choose M L n m).time ≤ 50+M*(10*M+55) := by
  have p := quotient_le M (External.scale L M).val (min n m)
  simp only [choose,bind_time,External.scale_le,Pulse.low,(capOne_ok _).1]
  rw [show 50+M*(10*M+55) = 50+10*M+M*(10*M+5+40) by ring]
  omega

end Inventory

end
end FastLDMI.Global.Finder
