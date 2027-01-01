import FastLDMI.Tier.RestorePrice.Post

/-! # Price width after the first lowering and the actual merge -/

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


variable {δ : ℤ} {r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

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
    (t : Answer ξ.Q w₀.output w₁.output M N (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) B)

include z u t in
theorem full_cross (v : Zone ξ m δ β.key w₀ M A) (v' : Zone ξ m l β.key w₁ N (B*A)) :
    Respects (-w₁.output.q) w₁.output.q (Sectional.enter β.key α.key w₁.links) := by
  intro i j n
  have e := enter_align z.merges _ n
  have r : β.key i ≠ β.key j := fun h => n (enter_between z.merges _ i j h)
  rw [Sectional.enter,Matrix.sub_apply,diagonal_in e,diagonal_out r,sub_zero] at n
  have side : ρ.down i ≠ ρ.down j := fun y => r ((z.partition i j).mpr ⟨e,y⟩)
  change -w₁.output.q i ≤ w₁.output.q j
  cases a : ρ.down i
  · have b : ρ.down j := by cases y : ρ.down j; exact (side (a.trans y.symm)).elim; rfl
    have f : Alt w₁.links := by rw [v'.links]; exact Table.inBasis_alt ξ.alt _
    rw [f.skew,neg_ne_zero] at n
    have h := z.cross u v v' t b a e.symm n
    omega
  have b : ρ.down j = false := by cases y : ρ.down j; rfl; exact (side (a.trans y.symm)).elim
  have h := z.cross u v v' t a b e n
  omega

include z u t in
theorem post_price (d : Paid ξ β w₀ A 0) :
    Paid ξ α w₁ (B*A) (10*s) := by
  intro i r
  have w : ∀ j, B⁻¹ j i ≠ 0 →
      Dominates (α.tip i) w₀.output.q A j ((s:ℤ)+(s+0)) := by
    intro j y
    have a := active_align (ξ:=ξ) t (z.shared u) y
    exact other_price (z.child.drift j) (z.upper.drift i)
      (d _ (real_group z.child.clean r a.symm))
  rw [Dominates,Matrix.mul_inv_rev,←Matrix.mul_assoc]
  have h := move_price (q₁:=w₁.output.q) (l:=2*(↑(4*s):ℤ)) t.back w
  rw [show (10:ℤ)*s = (s+(s+0)) + 2*↑(4*s) by omega]
  exact h

include z u in
theorem reduced (v : Zone ξ m δ β.key w₀ M A) (d : Paid ξ β w₀ A 0)
    (h : Moved ξ m δ β.key w₀ M A (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) w₁) :
    Ready ξ m (δ-8*s) α (WeakPrice.union β.key α.key w₁) (10*s) := by
  obtain ⟨N,B,f,v'⟩ := h
  refine ⟨N,B*A,?_,z.post_price (w₁:=w₁) u f d⟩
  exact (v'.merge z.merges z.upper.last z.upper.clean (z.full_cross u f v v')).relax (by omega)

end Branch
end
end FastLDMI.Tier.RestorePrice
