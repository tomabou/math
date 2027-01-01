import FastLDMI.Tier.WeakPrice.Union

/-! # The union and the unchanged external table satisfy the old-coordinate law -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


theorem restrict_twice (e : Merges g k) (X : Matrix V V K) :
    Sectional.diagonal g (Sectional.diagonal k X) = Sectional.diagonal g X := by
  ext i j
  by_cases p : g i = g j
  · rw [diagonal_in p,diagonal_in p,diagonal_in (e p)]
  rw [diagonal_out p,diagonal_out p]

theorem Zone.entered (v : Zone ξ m δ g w₀ M A) (u : Merges k ξ.top.m) :
    Sectional.enter g k (Table.inBasis A ξ.cross) = Sectional.enter g k w₀.links := by
  rw [v.internal,Sectional.enter,Sectional.enter,restrict_twice v.last,restrict_twice u]

theorem Zone.merge (v : Zone ξ m δ g w₀ M A) (e : Merges g k)
    (u : Merges k ξ.top.m) (t : Clean ξ.mate k)
    (r : Respects (-w₀.output.q) w₀.output.q (Sectional.enter g k w₀.links)) :
    Zone ξ m δ k (WeakPrice.union g k w₀) M A := by
  refine ⟨?_,v.normal,v.clear,v.single,v.links,v.extra,u,t⟩
  rw [← v.entered u] at r
  have h := v.sweep.joined e ξ.alternating ξ.blank r
  rw [WeakPrice.join,v.entered u] at h
  exact h

theorem Zone.relax (v : Zone ξ m δ g w₀ M A) (e : l ≤ δ) :
    Zone ξ m l g w₀ M A :=
  ⟨v.sweep,v.normal,fun _ u => (v.clear _ u).mono e,v.single,v.links,v.extra,v.last,v.clean⟩

end
end FastLDMI.Tier.WeakPrice
