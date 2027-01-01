import FastLDMI.Tier.WeakPrice.Region

/-! # The two forms of test certification at a chronological cut -/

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


theorem read_at (v : Prefix x σ X u₀)
    (b : Blank σ X) (a : Alt X) (z : σ i = i) (u : Scope σ u₀.m h c)
    (s : Rows σ G) (t : Weak.Compatible p u₀.q G) (d : Trial.EqualOn c (G*u₀.A) F) :
    Shield x σ X F p c i :=
  shield_read v z s t d (keep_diag b a u)

theorem contact_at (v : Prefix x σ X u₀) (k : After σ X u₀ u₁)
    (b : Blank σ X) (a : Alt X) (z : σ i = i)
    (u : Scope σ u₁.m h c) (o : Except σ u₀.m h c)
    (s : Rows σ E) (r : Columns u₀.m h E)
    (t : ∀ ⦃j l⦄, (E * u₀.Aᵀ) j l ≠ 0 → u₀.q l ≤ p j)
    (d : Trial.EqualOn c (E*X) F) :
    Shield x σ X F p c i := by
  have r₀ := Track.aligned v
  have s₀ := Track.fixed v
  have d₀ := Track.unit v
  have j₀ := Track.merge k
  have e : Lower σ u₀.m h p u₀.q (E*u₀.Aᵀ) :=
    ⟨rows_tr s s₀,columns_tr r r₀,t⟩
  apply shield_contact v k z e (Table.inBasis_alt (enter_alt _ _ a) _)
    (Tiny.between_basis r₀ (enter_between j₀ _)) (blank_basis (enter_blank b _ _) s₀ d₀)
  · rw [basis_enter d₀]
    intro i j p q
    exact (keep_enter b a j₀ u o r i j p q).trans (d i j p q)
  rw [slab_back d₀,Sectional.enter,sub_add_cancel]
  exact keep_diag b a u

end
end FastLDMI.Tier.WeakPrice
