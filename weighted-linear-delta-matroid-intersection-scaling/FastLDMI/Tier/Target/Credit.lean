import FastLDMI.Tier.Target.Effect

/-! # Inductive price balance during a sequence of owner batches -/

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


def Credit (ξ : Base V K) (m : ℕ) (δ : ℤ) (α : RestorePrice.Jobs V K)
    (b : ℕ) (c : V → Prop) (w : Tiny.Work V K) :=
  ∃ M A, Zone ξ m δ α.key w M A ∧ Paid ξ α w A b ∧
    ∀ i, ξ.mate i ≠ i → c i → Dominates (α.tip i) w.output.q A i 0

theorem credit_start (z : Ready ξ m δ α w₀ b) :
    Credit ξ m δ α b (fun _ => False) w₀ := by
  obtain ⟨M,A,u,w⟩ := z
  exact ⟨M,A,u,w,fun _ _ r => r.elim⟩

theorem credit_finish (z : Credit ξ m δ α b c w₀) (r : ∀ i, c i) :
    Ready ξ m δ α w₀ 0 := by
  obtain ⟨M,A,u,_,w⟩ := z
  exact ⟨M,A,u,fun i a => w i a (r i)⟩

theorem Batch.next (b₀ : Batch ξ s α η D₀ σ₀)
    (v : Zone ξ m δ α.key w₀ M A) (d : Paid ξ α w₀ A b)
    (p : ∀ i, ξ.mate i ≠ i → c i → Dominates (α.tip i) w₀.output.q A i 0)
    (u : Moved ξ m δ α.key w₀ M A (stamp α.key σ₀) (due η σ₀)
      (forms η α.key σ₀ w₀.extra) b w₁) :
    Credit ξ m (δ-2*b) α b (fun i => c i ∨ Covers ξ α D₀ i) w₁ := by
  obtain ⟨N,B,e,v'⟩ := u
  refine ⟨N,B*A,v',?_,?_⟩
  · intro i r
    by_cases h : Covers ξ α D₀ i
    · exact (b₀.restored v v' e r h).relax (by omega)
    exact idle_dominates e (b₀.no_contact r h) (d i r)
  intro i r t
  by_cases h : Covers ξ α D₀ i
  · exact b₀.restored v v' e r h
  exact idle_dominates e (b₀.no_contact r h) (p i r (t.resolve_right h))
end
end FastLDMI.Tier.Target
