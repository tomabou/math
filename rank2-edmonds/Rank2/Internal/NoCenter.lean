import Rank2.Internal.SelectKit
import Rank2.Internal.AtomicReduction

/-! Reduction of the two scalar transfer contracts to atoms having
no universal vertex. No uncharged graph subroutine remains in this
reduction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial
open Rank2.Internal.Star (Rates Times Allowed exponent)
open Bridge (frames)

variable {ε D : ℝ} {R : Rates} {need : Bool}

structure Bill (need : Bool) (R : Rates) (ε D : ℝ) where
  m : ℕ
  times : Times
  residual : ℕ
  kit : Allowed R ε m times
  bound : (residual:ℝ) ≤ D*(width m:ℝ)^(exponent need ε)

theorem budget_center (need : Bool) (R : Rates) (hε : 0 < ε) (hD : 0 < D) :
    ∃ E : ℝ, 0 < E ∧ ∀ p : Bill need R ε D,
      (fullW need p.m (frames p.m) p.residual (R.bill p.m p.times):ℝ)
        ≤ E*(width p.m:ℝ)^(exponent need ε) := by
  let m := fun p : Bill need R ε D => p.m
  have ht := Star.allowed_costs (m := m) (R := R) (t := fun p => p.times) hε (fun p => p.kit)
  have hr : Growth m (exponent need ε) (fun p => p.residual) := ⟨D,hD,fun p => p.bound⟩
  exact ht.full hε hr

theorem ResidualSpeed.atom (h : ResidualSpeed need (exponent need ε)) (hε : 0 < ε) :
    AtomSpeed need (exponent need ε) := by
  obtain ⟨c,R,hR⟩ := Star.available hε
  obtain ⟨b,D,P,hD,hq⟩ := h
  obtain ⟨Q,hQ⟩ := Star.total_bits R P
  obtain ⟨E,hE,he⟩ := budget_center need R hε hD
  refine ⟨c+b,E,Q,hE,?_⟩
  intro d m hd
  rw [Nat.add_mul] at hd
  have ht : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hr := Nat.mul_le_mul_left c ht
  obtain ⟨F,t,hF,ht'⟩ := hR d m (by omega)
  obtain ⟨q,w,hq',hw⟩ := hq d m (by omega)
  by_cases hm : 0 < m
  · exact ⟨_,_,reduce_ok hF (Bridge.frames_pos m) ⟨0,hm⟩ hF.grid hq'
      (Q := Q) (fun h => hQ m h d t),he ⟨m,t,w,ht',hw⟩⟩
  · refine ⟨.pair (.flag false) (.tab fun _ => .lit false),0,?_,by simp; positivity⟩
    intro K _ _ g h z a C b hz hh ha hc hb hl hv hm'
    exact (hm hm').elim

theorem ResidualSpeed.speed (h : ResidualSpeed true (5/2+ε)) (hε : 0 < ε) :
    Internal.Speed ε :=
  (ResidualSpeed.atom (need := true) h hε).speed hε

theorem ResidualSpeed.decision (h : ResidualSpeed false (9/4+ε)) (hε : 0 < ε) :
    Decision.Speed ε :=
  (ResidualSpeed.atom (need := false) h hε).decision hε

end Rank2.Internal.Cut
