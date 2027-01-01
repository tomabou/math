import FastLDMI.Tier.Target.Select

/-! # Simultaneous old reading tests share one ordinary movement -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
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

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}


namespace Batch
variable (b₀ : Batch ξ s α η D₀ σ₀)
include b₀

theorem scope (a : stamp α.key σ₀ i = α.key h) :
    Scope ξ.mate (α.tip h).m h (fun z => stamp α.key σ₀ z = stamp α.key σ₀ i) := by
  intro j e r
  exact (b₀.sound.contain (((b₀.load.shared α.key j r).trans e).trans a).symm).symm

theorem paid_support (v : Zone ξ m δ α.key w₀ M A) :
    WeakPrice.Supported ξ.low ξ.mate (stamp α.key σ₀) ξ.cross
      (forms η α.key σ₀ w₀.extra * A) (due η σ₀) := by
  rw [undo_forms v]
  intro i j a e
  obtain ⟨h,r,t⟩ := b₀.present a e
  refine read_at (b₀.sound.path h) ξ.blank ξ.alternating a.first
    (b₀.scope t) (b₀.source _) (b₀.fits h) ?_
  intro i' j' u w
  exact b₀.rows_match r i' j' (Eq.trans u t) (Eq.trans w t)

theorem permit (v : Zone ξ m δ α.key w₀ M A) (d : Paid ξ α w₀ A b) :
    Ticket ξ α.key w₀ A (stamp α.key σ₀) (due η σ₀) (forms η α.key σ₀ w₀.extra) b :=
  ⟨b₀.load.shared _,b₀.valid v d,b₀.paid_support v⟩

end Batch
end
end FastLDMI.Tier.Target
