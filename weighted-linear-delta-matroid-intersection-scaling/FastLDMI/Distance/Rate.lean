import FastLDMI.Distance.Compose

/-! # Conversion between numerical lengths and table lengths -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] [Field K]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x : Store (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
  {P : Finset W} {u v : W → ℕ} {i j : T} {f : Finset I} {c : ℤ} {k : ℕ}

def twice (B : Tree T W) : Tree T W := {B with len := fun i => 2 * B.len i}
def double (u : W → ℕ) (v : W) := 2 * u v

section
omit [DecidableEq W] [DecidableEq T] [Fintype T]

theorem twice_shape (h : B.Shape) : (twice B).Shape :=
  ⟨h.size,h.src_mem,h.dst_mem,h.placed,h.colored,h.cuts,h.route⟩

theorem twice_metric (B : Tree T W) (i j : W) :
    (twice B).metric i j = 2 * B.metric i j := by
  simp [Tree.metric,twice,mul_sum,mul_ite]

theorem twice_shorten (B : Tree T W) (u : W → ℕ) :
    (twice B).shorten (double u) = twice (B.shorten u) := by
  simp only [Tree.shorten,twice,double,Nat.mul_sub,Nat.mul_add]

theorem twice_legal (h : B.Legal u) : (twice B).Legal (double u) := by
  intro e t; have := h e t
  simp only [twice,double]; omega

end

omit [DecidableEq T] [Fintype T] in
theorem clean_next (l : B.Legal (duration P 1)) (v : W) (h : v ∈ P) :
    B.Clean v := by
  intro e he
  obtain ⟨t,g⟩ := (B.mem_incident _ _).mp he
  have w := l e t
  have : duration P 1 v = 1 := if_pos h
  rcases g with p|p <;> rw [p] at w <;> omega

def Ahead (B : Tree T W) (S : Chart T I K) (q : Axes T I → ℤ) (u : W → ℕ) :=
  ∀ i ∈ S.live, q (inl i) = -(2*S.price i) - u (B.pos i)

variable {q : Axes T I → ℤ}

namespace Ahead
variable (a : Ahead B S q u)
include a

omit [Fintype T] [Fintype I] [Field K] [DecidableEq W] [DecidableEq I] in
theorem residual_eq (n : i ≠ j) (m : i ∈ S.live) (r : j ∈ S.live)
    (e : B.pos i = B.pos j) (f : Finset I) :
    residual S q {i,j} f = 2 * (S.gap {i,j} f - u (B.pos i)) := by
  rw [residual,Chart.gap,sum_pair n,sum_pair n,a _ m,a _ r,e]
  omega

omit [Fintype T] [Fintype I] [Field K] [DecidableEq W] [DecidableEq T] [DecidableEq I] in
theorem matched (h : u = double v) : Matched (S.priceUp (B.prices v)) q := by
  intro i y
  change q _ = -(2*(S.price i + v (B.pos i)))
  rw [a i y,h,double]; simp only [Nat.cast_mul,Nat.cast_ofNat]; omega

omit [DecidableEq W] [Fintype T] [Fintype I] [Field K] [DecidableEq T] [DecidableEq I] in
theorem sync (h : ∀ v ∈ P, u v = k) : Sync ((twice B).shorten u) S q P k := by
  intro i w p
  rw [a i w,h (B.pos i) p]; omega

omit [DecidableEq W] [DecidableEq I] in
theorem strict (s : ∀ v ∈ P, ∀ g, B.AtGap S v g → (u v : ℤ) < g) :
    Strict ((twice B).shorten u) S q P := by
  intro i j f n p e w
  rw [a.residual_eq n (w.1 (by simp)) (w.1 (by simp)) e]
  have t := s (B.pos i) p _ ⟨i,j,f,n,rfl,e.symm,w,rfl⟩
  omega

end Ahead

omit [DecidableEq W] in
theorem Frame.proved (a : Frame ((twice B).shorten u) S D x L) (p : Ahead B S x.q u)
    {v : W} {g : ℤ} (r : B.AtGap S v g) : u v ≤ g := by
  obtain ⟨i,j,f,n,e,h,y,rfl⟩ := r
  have t := a.forest.toSurface.residual_nonneg a.alt y.2
  rw [p.residual_eq n (y.1 (by simp)) (y.1 (by simp)) (e.trans h.symm),e] at t
  omega

end
end FastLDMI.Distance
