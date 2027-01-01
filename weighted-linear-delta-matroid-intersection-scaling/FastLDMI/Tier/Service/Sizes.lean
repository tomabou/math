import FastLDMI.Tier.Service.Rate

/-! # Choosing height and solver scales without an asymptotic cutoff -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable {S T : ℝ} {g₀ : MM.Kernels}

structure Size (m N M u : ℕ) : Prop where
  pos : 0 < m
  large : 12*m+1 ≤ N
  cover : N ≤ M^2
  height : M^2 ≤ 4*N
  fourth : N ≤ u^4
  limited : u ≤ M
  high : 3 ≤ M
  up : 0 < u

def depth (H : ℕ) := Numeric.Dispatch.root (Numeric.Dispatch.root H)

theorem power (H : ℕ) : H ≤ depth H ^ 4 := by
  rw [depth,show 4 = 2*2 by rfl,pow_mul]
  exact (Nat.lt_succ_sqrt' H).le.trans (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _).le 2)

theorem boundedRoot (h : H < M^2) : Numeric.Dispatch.root H ≤ M := by
  by_contra! x
  have : M ≤ Nat.sqrt H := by unfold Numeric.Dispatch.root at x; omega
  exact h.not_ge ((Nat.pow_le_pow_left this _).trans (Nat.sqrt_le' _))

theorem size (p : 0 < m) (q : 12*m+1 ≤ N) :
    Size m N (Numeric.Dispatch.root N) (depth N) := by
  have h : 3 ≤ Numeric.Dispatch.root N := by
    have a : N < Numeric.Dispatch.root N^2 := Nat.lt_succ_sqrt' N
    by_contra! u
    have z := Nat.pow_le_pow_left (show Numeric.Dispatch.root N ≤ 2 by omega) 2
    omega
  have t : Numeric.Dispatch.root N < Numeric.Dispatch.root N^2 := by nlinarith
  exact ⟨p,q,(Nat.lt_succ_sqrt' _).le,root_sq (by omega),power _,boundedRoot t,h,root_pos _⟩

namespace Size
variable (p : Size m N M u)
include p

theorem short (b : H ≤ 2*M) :
    Fits N m M H u (depth H) (depth H) .short := by
  have v := p.height
  exact ⟨p.large,(by have := p.high; omega),p.cover,p.limited,root_pos _,le_rfl,
    fun e => by contradiction,fun _ => (Nat.pow_le_pow_left b _).trans (by
      rw [mul_pow]; omega)⟩

theorem dense (H : ℕ) : Fits N m M H u u u .dense :=
  ⟨p.large,(by have := p.high; omega),p.cover,p.limited,p.up,le_rfl,fun _ => le_rfl,
    fun e => by contradiction⟩

theorem numerical : 0 < Material.scale (Stream.GridSize m m) ∧
    Material.scale (Stream.GridSize m m) ≤ N ∧ Stream.GridSize m m+2 ≤ N := by
  have u := p.pos
  have v := p.large
  unfold Material.scale Stream.GridSize
  omega

theorem wide (g : MM.Realizes g₀ ε S T B C) :
    Scale g₀ ε S T B C m N m M u u := by
  obtain ⟨a,b,t⟩ := p.numerical
  have w : m ≤ u^4 := by have := p.large; have := p.fourth; omega
  exact ⟨⟨p.pos,⟨g.menu,g.positive.le,a,p.up,Or.inr (b.trans p.fourth),
    Or.inl (b.trans p.cover)⟩,p.limited⟩,
    ⟨g,p.pos,t,p.cover,p.fourth,p.up,Or.inl w⟩⟩

theorem limited_depth (b : H ≤ 2*M) : depth H ≤ M := by
  have v := p.high
  have h : H < M^2 := by nlinarith
  have u := boundedRoot h
  exact boundedRoot (by nlinarith)

theorem thin (g : MM.Realizes g₀ ε S T B C) (d : H ≤ 2*M) :
    Scale g₀ ε S T B C m N H M u (depth H) := by
  obtain ⟨a,b,t⟩ := p.numerical
  exact ⟨⟨p.pos,⟨g.menu,g.positive.le,a,root_pos _,Or.inl (power _),
    Or.inl (b.trans p.cover)⟩,p.limited_depth d⟩,
    ⟨g,p.pos,t,p.cover,p.fourth,root_pos _,Or.inl (power _)⟩⟩

end Size


end
end FastLDMI.Tier.Service
