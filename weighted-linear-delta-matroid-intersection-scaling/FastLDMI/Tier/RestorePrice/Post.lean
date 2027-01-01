import FastLDMI.Tier.RestorePrice.Ticket

/-! # A lowered contact row on an idle side is the actual joined contact -/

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



theorem idle_col (t : Answer ξ.Q x y M N k p F b B) (a : Idle k (singles ξ.mate) i) :
    ∀ j, B⁻¹ j i = (1:Matrix V V K) j i := by
  have w := t.col i (by rw [ξ.mates]; exact a)
  intro j
  have r : (B⁻¹ * B) j i = (1:Matrix V V K) j i := by rw [nonsing_inv_mul _ t.unit]
  simpa [Matrix.mul_apply,w,Matrix.one_apply] using r

theorem idle_link (v : Zone ξ m δ g w₀ M A) (v' : Zone ξ m l g w₁ N (B*A))
    (t : Answer ξ.Q w₀.output w₁.output M N k p F b B)
    (a : Idle k (singles ξ.mate) i) (j : V) :
    w₁.links i j = (w₀.links * B⁻¹) i j := by
  rw [v'.links,inBasis_mul,←v.links,Table.inBasis,Matrix.mul_assoc]
  conv_lhs => rw [Matrix.mul_apply]
  simp [idle_col (ξ:=ξ) t a,Matrix.one_apply]

theorem active_align (t : Answer ξ.Q x y M N k p F b B)
    (a : SameReal ξ.mate g k) : Aligned g B⁻¹ := by
  have u : Stationary ξ.P.mate B := ξ.mates ▸ t.fixed
  exact (change_a u (show Aligned k B from t.loc) (fun j r => (a j r).symm)).inverse

namespace Branch

variable (z : Branch ξ s α β ρ) (u : Shuttle ξ.mate τ)
include z u

theorem after_block (v : Zone ξ m δ β.key w₀ M A) (v' : Zone ξ m l β.key w₁ N (B*A))
    (t : Answer ξ.Q w₀.output w₁.output M N (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) B)
    (a : ρ.down i) (b : ρ.down j = false) (e : α.key i = α.key j) :
    (blockRows β.key τ ρ w₀.links * B⁻¹) (τ i) j = w₁.links i j := by
  rw [idle_link v v' t (z.detached u a)]
  refine sum_congr rfl fun h _ => ?_
  dsimp only
  by_cases r : B⁻¹ h j = 0
  · rw [r,mul_zero,mul_zero]
  have x := active_align (ξ:=ξ) t (z.shared u) r
  have y := (z.sibling a b e).trans x.symm
  rw [blockRows,of_apply,label,u.inverse,if_pos a,if_pos ⟨a,y⟩]

theorem cross (v : Zone ξ m δ β.key w₀ M A) (v' : Zone ξ m l β.key w₁ N (B*A))
    (t : Answer ξ.Q w₀.output w₁.output M N (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) B)
    (a : ρ.down i) (b : ρ.down j = false) (e : α.key i = α.key j) (r : w₁.links i j ≠ 0) :
    0 ≤ w₁.output.q i + w₁.output.q j := by
  rw [←z.after_block u v v' t a b e] at r
  have h := t.fit r
  rw [quote,Function.comp_apply,u.inverse] at h
  rw [t.price i (by rw [ξ.mates]; exact z.detached u a)]
  exact h

end Branch
end
end FastLDMI.Tier.RestorePrice
