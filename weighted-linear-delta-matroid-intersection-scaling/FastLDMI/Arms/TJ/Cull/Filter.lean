import FastLDMI.Arms.TJ.Cull.Plane

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

variable [DecidableEq K] {p : Plane K}

namespace Plane

def detect (p : Plane K) (a : K) :=
  p.full || decide (p.fst ≠ a*p.snd)

def remain (p : Plane K) (a : K) :=
  p.full || (decide (p.snd ≠ 0) && decide (p.fst = a*p.snd))

theorem detection : p.detect a = true ↔ ∃ x y, p.Has x y ∧ x ≠ a*y := by
  simp only [detect,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (b|b)
    · exact ⟨1,0,.inl b,by simp⟩
    exact ⟨p.fst,p.snd,.inr ⟨1,by simp,by simp⟩,b⟩
  rintro ⟨x,y,h|⟨t,rfl,rfl⟩,n⟩
  · exact .inl h
  exact .inr (fun w => n (by rw [w,mul_assoc]))

theorem remainder : Can (p.remain a) y ↔ p.Has (a*y) y := by
  simp only [remain,Can,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((b|⟨q,w⟩)|rfl)
    · exact .inl b
    · exact .inr ⟨y/p.snd,by rw [w,mul_assoc,mul_div_cancel₀ _ q],(mul_div_cancel₀ _ q).symm⟩
    · rw [mul_zero];exact p.zero
  rintro (h|⟨t,w,rfl⟩)
  · exact .inl (.inl h)
  by_cases h : p.snd*t = 0
  · exact .inr h
  rw [←mul_assoc] at w
  exact .inl (.inr ⟨left_ne_zero_of_mul h,mul_right_cancel₀ (right_ne_zero_of_mul h) w.symm⟩)

def reduce (p : Plane K) (b : K) (f : Bool) : Plane K :=
  if f = true ∧ b ≠ 0 then ⟨p.full,p.fst,p.snd/b⟩ else prod p.horizontal f

theorem reduction : (p.reduce d f).Has x y ↔ p.Has x (d*y) ∧ Can f y := by
  rw [reduce]
  split
  next h =>
    have q := h.2
    simp only [Has,Can,h.1,true_or,and_true]
    apply or_congr_right
    apply exists_congr
    intro t
    rw [div_mul_eq_mul_div,eq_div_iff q,mul_comm y d]
  next h =>
    rw [mem_prod,horizontal_iff]
    by_cases w : Can f y
    · have u : d*y = 0 := by
        rcases w with w|w
        · exact mul_eq_zero_of_left (not_ne_iff.mp (fun n => h ⟨w,n⟩)) _
        rw [w,mul_zero]
      rw [u]
    simp [w]

end Plane

end Cull

end
end FastLDMI.Arms.TJ
