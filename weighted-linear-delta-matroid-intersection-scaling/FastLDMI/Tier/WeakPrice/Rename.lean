import FastLDMI.Tier.WeakPrice.Margin

/-! # Allocating and releasing synthetic slots leaves the real certificate unchanged -/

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


def SameReal (σ g k : V → V) := ∀ i, σ i ≠ i → g i = k i

theorem renamed (v : Blank σ X) (w : Alt X)
    (t : SameReal σ g k) :
    Sectional.diagonal g X = Sectional.diagonal k X := by
  ext i j
  by_cases a : σ i = i
  · simp [Sectional.diagonal,v _ a]
  by_cases b : σ j = j
  · simp [Sectional.diagonal,v.zero w b]
  simp only [Sectional.diagonal,of_apply,t i a,t j b]

theorem change_m (v : Clean σ g₁) (m : Merges g₁ g)
    (u : SameReal σ g k) : Merges g₁ k := by
  intro i j e
  by_cases a : σ i = i
  · rw [v.2 _ a _ e.symm]
  by_cases b : σ j = j
  · rw [v.2 _ b _ e]
  rw [←u i a,←u j b,m e]

theorem change_a (v : Stationary σ A) (a : Aligned g A)
    (u : SameReal σ g k) : Aligned k A := by
  intro i j n
  by_cases e : i = j
  · rw [e]
  have r : σ i ≠ i := fun y => n (by rw [v.row _ y,one_apply,if_neg e])
  have t : σ j ≠ j := fun y => n (by rw [v.col _ y,one_apply,if_neg e])
  rw [←u i r,←u j t,a n]

namespace Context
variable (v : Context P Q Y x y L M X A g)
include v

theorem rename (b : Blank P.mate X) (a : Alt X) (u : SameReal P.mate g k) :
    Context P Q Y x y L M X A k := by
  refine ⟨v.old,v.now,v.mates,v.offsets,v.monotone,
    change_m (clean_cache v.old) v.fibers u,⟨?_,?_⟩,v.unit,
    change_a v.fixed v.groups u,v.fixed,v.blank,?_⟩
  · intro i j n
    have r : P.mate i ≠ i := fun p => n (v.blank _ p _)
    have t : P.mate j ≠ j := fun p => n (v.blank.zero (v.now.alt (Span.all V)) p _)
    rw [←u i r,←u j t,v.here.contact n]
  · intro i
    have z : Clean P.mate y.m := v.mates ▸ clean_cache v.now
    exact change_m z (group_cut v.here) u (v.now.fixed _ trivial)
  rw [← renamed b a u]
  exact v.law

theorem moved (d : Cache Q Y All z N) (k : Place z g)
    (h : Answer Q y z M N g p F b B) :
    Context P Q Y x z L N X (B*A) g := by
  have e : Stationary P.mate B := v.mates ▸ h.fixed
  refine ⟨v.old,d,v.mates,v.offsets,v.monotone,v.fibers,k,
    by rw [det_mul]; exact h.unit.mul v.unit,
    (show Aligned g B from h.loc).mul v.groups,fixed_mul e v.fixed,v.mates ▸ h.blank,?_⟩
  rw [h.total,v.law,←Matrix.mul_assoc,basis_mul]

end Context

end
end FastLDMI.Tier.WeakPrice
