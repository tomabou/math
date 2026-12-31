import Rank2.Forest.Hardware

/-! A uniform budget for simultaneous moves. The rate is charged by
the number of local slots and the full bound is charged once per retry,
including all conditions outside the moving sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge Polynomial Secant Micro

structure Allowance where
  M : ℕ
  U : ℕ
  size : ℕ
  fuel : ℕ
  read : ℕ
  input : ℕ
  small : ℕ
  alpha : ℕ

namespace Allowance
variable {d m : ℕ} {J : Type} [Fintype J] {E : Engine d m J}
    {ε D : ℝ} {P Q : ℕ[X]} {a : Allowance}

def point (a : Allowance) := a.small + a.alpha + 3
def height (a : Allowance) := ceilingH a.M a.input a.point + a.input + 7
def bump (a : Allowance) (P : ℕ[X]) := P.eval (a.height+a.M)
def lazyH (a : Allowance) (P : ℕ[X]) := a.height+a.fuel*a.bump P
def peak (a : Allowance) (P Q : ℕ[X]) :=
  let h := a.lazyH P
  let H := pairH h
  a.bump P + H + Q.eval (a.alpha+H+a.size+a.U) + facingH h + checkH h

def extra (a : Allowance) := entryW (2*width a.size)
def limit (a : Allowance) := a.read+2+a.fuel*a.extra
def localRate (a : Allowance) (ε D : ℝ) :=
  4 + 800*a.M + 20*(a.M*boost ε D a.U a.size)
def slots (a : Allowance) (ε D : ℝ) :=
  3200*width a.size+32*pairW a.limit+width a.size*boost ε D a.U a.size
def rate (a : Allowance) (ε D : ℝ) :=
  a.M + a.limit + 10 + facingW a.limit 2 + detectW a.limit 1 +
    a.localRate ε D + a.slots ε D
def full (a : Allowance) (ε D : ℝ) := (a.U+1)*a.slots ε D

def budget (a : Allowance) (ε D : ℝ) (P Q : ℕ[X]) : Capacity :=
  ⟨a.size,a.U,a.rate ε D,a.full ε D,a.limit,a.extra,a.height,
    a.lazyH P,a.bump P,a.peak P Q,a.point,a.alpha⟩

structure Enough (a : Allowance) : Prop where
  order : a.alpha ≤ a.small
  narrow : 2*width a.size ≤ a.M

theorem point_le (a : Allowance) : a.point ≤ a.height := by
  unfold height ceilingH
  omega

theorem room (a : Allowance) (ε D : ℝ) (P Q : ℕ[X]) :
    Room (a.budget ε D P Q) a.fuel :=
  ⟨Nat.le_add_left ..,Nat.le_add_left ..⟩

theorem reads (a : Allowance) (ε D : ℝ) (P Q : ℕ[X]) :
    (a.budget ε D P Q).reads a.fuel = a.read+2 := by
  simp only [Capacity.reads,budget,limit,Nat.add_sub_cancel]

theorem height_eq (a : Allowance) (ε D : ℝ) (P Q : ℕ[X]) :
    (a.budget ε D P Q).lazyH a.fuel = a.height := by
  simp only [Capacity.lazyH,budget,lazyH,Nat.add_sub_cancel]

theorem Enough.limits (ha : Enough a) (ε D : ℝ) (P Q : ℕ[X]) :
    Limits (a.budget ε D P Q) a.small := by
  refine ⟨ha.order,le_rfl,?_,?_,?_,?_,?_⟩
  all_goals simp only [budget,rate,peak]
  · unfold limit; omega
  all_goals omega

theorem local_cost {s w : ℕ} (hε : 0 < ε) (hD : 0 < D) (hs : s ≤ a.size)
    (hw : w ≤ a.M*width s*boost ε D a.U s) :
    slideW s a.M (2*width s) w ≤ (s+1)*a.localRate ε D := by
  have ht := hw.trans (Nat.mul_le_mul_left _ (boost_mono hε hD hs))
  unfold slideW localRate
  rw [show width s = s+1 by unfold width; omega] at ht ⊢
  nlinarith only [ht]

theorem pair_cost {s u w : ℕ} (hε : 0 < ε) (hD : 0 < D) (hs : s ≤ a.size)
    (hw : w ≤ width u*width s*boost ε D a.U s) :
    2*Access.work s u (pairW a.limit)+w ≤ (u+1)*a.slots ε D := by
  have hs' : width s ≤ width a.size := by unfold width; omega
  have ht := hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs') (boost_mono hε hD hs))
  have hl := Nat.mul_le_mul_left (u+1) hs'
  unfold slots Access.work
  rw [show width u = u+1 by unfold width; omega] at ht
  rw [show width s = s+1 by unfold width; omega] at hl
  nlinarith only [ht,hl]

theorem Enough.rated (ha : Enough a) (hε : 0 < ε) (hD : 0 < D)
    (h : Built E a.M a.U ε D P Q) :
    Rated E (a.budget ε D P Q) := by
  refine ⟨?_,?_,?_,a.point_le,?_,?_,?_,?_⟩
  · exact Nat.le_add_left ..
  · exact Nat.le_add_right ..
  · simp only [budget,Capacity.chartH,peak]; omega
  · simp only [budget,point]; omega
  · have := h.sites
    simp only [budget,rate]; omega
  · intro s hs
    change s ≤ a.size at hs
    have hk := ha.narrow
    have hv : 2*width s ≤ a.M := by unfold width at *; omega
    obtain ⟨w,F,G,hj,hw,hh⟩ := h.slide s hv a.height
    refine ⟨_,_,_,_,_,hj,(local_cost hε hD hs hw).trans (Nat.mul_le_mul_left _ ?_),?_,?_,?_⟩
    · simp only [budget,rate]; omega
    · simp only [budget,extra,entryW,width]; omega
    · simp only [budget,peak,bump]; omega
    · exact (Nat.le_add_left ..).trans hh
  · intro s u hs hu hv
    change s ≤ a.size at hs
    change u ≤ a.U at hv
    obtain ⟨w,hm,hw⟩ := h.pair s u hu hv
    refine ⟨_,_,hm,(pair_cost hε hD hs hw).trans (le_min ?_ ?_),?_⟩
    · apply Nat.mul_le_mul_left
      simp only [budget,rate]; omega
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hv _)
    · have hk := eval_mono Q (show a.alpha+pairH (a.lazyH P)+s+u ≤
        a.alpha+pairH (a.lazyH P)+a.size+a.U by omega)
      simp only [budget,Capacity.chartH,peak] at hk ⊢
      omega

end Allowance
end Rank2.Forest.Circuit
