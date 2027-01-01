import FastLDMI.Crest.Rows

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

variable {f₀ : V → K}

theorem link_rate (m : ¬Many x d h) (n : h ≠ i)
    (u : i ∈ wing) (v : x.nodes h = .fork l f₀ b r) :
    Grove.row x d i = d.row i + (prev₀).row i := by
  have y := u
  rw [← past z₀ w₀ k₀ m] at y
  rw [Grove.row_eq v (mem_part.mp y).2,combine,Pi.add_apply,Pi.sub_apply,Star.delta,
    if_neg n,sub_zero,peak_at v]
  exact congrArg _ (if_pos u).symm

theorem match_col (s : 2 ≤ M) (u : i ∈ wing)
    (y : Forest P (inside C) out N) (R : Matrix W V K) (j : W) :
    (R * total C P.mate x d) j i =
      (R * prior (priorEvent C h x d) * (Veil.act root₀)⁻¹) j i := by
  obtain ⟨g,_,v,_⟩ := affect z₀ w₀ k₀ s
  rw [column _ _ _ (legal g y).on,v,priorEvent]
  split
  next b =>
    rw [prior,Matrix.mul_one]
    by_cases t : i = h
    · rw [if_pos t,zero_mul,sub_zero,t,center z₀ w₀ k₀]
    rw [if_neg t,side z₀ w₀ k₀ u (Ne.symm t),
      new_row z₀ w₀ k₀ u (Ne.symm t) (add z₀ w₀ k₀ b),add_comm]
  next b =>
    obtain ⟨l,f₀,w,r,k⟩ := solo z₀ w₀ k₀ b s
    have d₀ := old z₀ w₀ k₀ b k
    have k₀' := (legal d₀.1 z₀.trim).on
    simp only [prior,old_column _ _ _ k₀',d₀.2.2,ite_true,eq_self,zero_mul,add_zero]
    by_cases t : i = h
    · subst i; simp only [if_pos rfl,ite_true,eq_self,zero_mul,add_zero,sub_zero,center z₀ w₀ k₀]
    rw [if_neg t,side z₀ w₀ k₀ u (Ne.symm t),
      new_row z₀ w₀ k₀ u (Ne.symm t) (modify z₀ w₀ k₀ b k),
      link_rate z₀ w₀ k₀ b (Ne.symm t) u k]
    simp only [if_neg t,ite_true,zero_mul,add_zero]
    ring


end
end FastLDMI.Crest
