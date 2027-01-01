import FastLDMI.Blocking.Pipe.Scalar.PowerRates

/-! One finite kernel family suffices on every axis up to the declared capacity. All monetary parameters here are bounds proved for the actual kernel evaluations. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

structure Permit (θ : MM.Kernels) (N q C : ℕ) : Prop where
  positive : 0 < N
  root : q*q = N
  charge : 0 < C
  square : MM.Schur.Good θ.wide
  block : θ.menu.Good
  wide : ∀ (K : Type) [Field K] {m : ℕ}, 0 < m → m ≤ N →
    θ.wide.work K m m m m ≤ C*(m*m*q)
  invert : ∀ (K : Type) [Field K] [DecidableEq K] {m : ℕ}, 0 < m → m ≤ N →
    ∀ A : Sq K m, (eliminate θ.wide A).cost ≤ C*(m*m*q)
  flush : ∀ (K : Type) [Field K] {m k : ℕ}, 0 < m → m ≤ N → k ≤ 2*m →
    θ.menu.time K (2*m) m m k ≤ C*(m*m+m*q*k)

structure Rates (θ : MM.Kernels) (r C : ℕ) : Prop where
  grid : 0 < r
  price : 0 < C
  bounds : ∃ σ τ ξ η : ℝ, MM.Realizes θ (rho r) σ τ ξ η ∧
    σ ≤ C ∧ ξ*8 ≤ C ∧ η*8 ≤ C

theorem permits_exist (h : 0 < r) : ∃ (θ : MM.Kernels) (C : ℕ), Rates θ r C := by
  obtain ⟨u,a,b,c,d,v⟩ := MM.matrix_kernels (rho_pos h)
  obtain ⟨C,k⟩ := exists_nat_gt (max a (max (c*8) (d*8)))
  have x := le_max_left a (max (c*8) (d*8))
  have y := le_max_right a (max (c*8) (d*8))
  have p : (0:ℝ) < C := v.wide.pos.trans (x.trans_lt k)
  exact ⟨u,C,h,by exact_mod_cast p,a,b,c,d,v,x.trans k.le,
    (le_max_left _ _).trans (y.trans k.le),(le_max_right _ _).trans (y.trans k.le)⟩

theorem Permit.root_pos (g : Permit θ N q C) : 0 < q := by
  by_contra! h
  have := g.positive
  rw [←g.root,Nat.eq_zero_of_le_zero h] at this
  omega

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
