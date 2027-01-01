import FastLDMI.Tier.RestorePrice.Rows

/-! # Certification of all contact rows on the first lowering pass -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}



namespace Branch
variable (z : Branch ξ s α β ρ) (u : Shuttle ξ.mate τ)
include z u

theorem inside (a : ρ.down (τ i)) : Scope ξ.mate (α.tip (τ i)).m (τ i)
    (fun j => label β.key τ ρ j = label β.key τ ρ i) := by
  intro j b d
  exact (z.upper.contain (z.other₀ u a (Eq.symm b) d).1).symm

theorem exception (a : ρ.down (τ i)) : Except ξ.mate (β.tip (τ i)).m (τ i)
    (fun j => label β.key τ ρ j = label β.key τ ρ i) := by
  intro j b d
  obtain ⟨f,g⟩ := z.other₀ u a (Eq.symm b) d
  exact z.apart a g f

theorem supported (v : Zone ξ m δ β.key w₀ M A) (d : Paid ξ β w₀ A 0) :
    WeakPrice.Supported ξ.low ξ.mate (label β.key τ ρ) ξ.cross
      (blockRows β.key τ ρ w₀.links * A) (quote τ w₀.output.q) := by
  intro i j t y
  have a := z.both u t y
  exact contact_at (z.child.path _) (z.path a) ξ.blank ξ.alternating t.first
    (z.inside u a) (z.exception u a) (z.source_rows u v _) (z.source_group u v a)
    (fun j k => z.source_price u d a j k) (z.test_values u v _)

theorem request (v : Zone ξ m δ β.key w₀ M A) (d : Paid ξ β w₀ A 0)
    (r : Budgeted ξ s) :
    Ticket ξ β.key w₀ A (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) :=
  ⟨z.shared u,z.block_test u v d r,z.supported u v d⟩

end Branch

end
end FastLDMI.Tier.RestorePrice
