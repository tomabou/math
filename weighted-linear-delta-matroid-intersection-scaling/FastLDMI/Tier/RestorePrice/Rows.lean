import FastLDMI.Tier.RestorePrice.Mask

/-! # Identifying the synthetic linear forms with physical contact rows -/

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

theorem seated (a : ρ.down (τ i)) (h : label β.key τ ρ j = label β.key τ ρ i)
    (f : ξ.mate j = j) : ρ.down (τ j) := by
  by_contra r
  exact equal_seated z.child.clean a (z.other a) h (by simpa using r) f

theorem masked_eq (v : Zone ξ m δ β.key w₀ M A) :
    Trial.EqualOn (fun j => label β.key τ ρ j = label β.key τ ρ i)
      (maskRows β.key τ ρ i (Table.inBasis A ξ.cross))
      (blockRows β.key τ ρ w₀.links) := by
  intro j h a b
  change label β.key τ ρ j = label β.key τ ρ i at a
  change label β.key τ ρ h = label β.key τ ρ i at b
  rw [maskRows,of_apply,blockRows,of_apply]
  by_cases q : ρ.down (τ j)
  · rw [if_pos ⟨q,a⟩]
    by_cases y : ξ.mate h = h
    · have e := (blank_basis ξ.blank v.sweep.fixed v.sweep.unit).zero
        (Table.inBasis_alt ξ.alternating A) y (τ j)
      rw [e]
      exact (if_neg (fun r => (z.sibling₀ u q r.2).2.2 y)).symm
    have d : label β.key τ ρ j = β.key h :=
      a.trans (b.symm.trans (z.unchanged u y))
    rw [if_pos ⟨q,d⟩,same_link v (z.upper.last (z.sibling₀ u q d).1)]
  rw [if_neg (fun y => q y.1),if_neg (fun y => q y.1)]

theorem test_values (v : Zone ξ m δ β.key w₀ M A) (i : V) :
    Trial.EqualOn (fun j => label β.key τ ρ j = label β.key τ ρ i)
      (maskRows β.key τ ρ i A⁻¹ᵀ * ξ.cross)
      (blockRows β.key τ ρ w₀.links * A) := by
  apply restore_same _ (change_a v.sweep.fixed v.sweep.groups (z.shared u)) v.sweep.unit
  rw [mask_mul,mask_mul]
  exact z.masked_eq u v

theorem source_rows (v : Zone ξ m δ β.key w₀ M A) (i : V) :
    Rows ξ.mate (maskRows β.key τ ρ i A⁻¹ᵀ) := by
  intro j k w
  obtain ⟨a,_,n⟩ := mask_need w
  exact ⟨z.slot u a,real_group z.child.clean (z.real a)
    (v.sweep.groups.inverse (show A⁻¹ k (τ j) ≠ 0 from n)).symm⟩

theorem source_group (v : Zone ξ m δ β.key w₀ M A) (a : ρ.down (τ i)) :
    Columns (β.tip (τ i)).m (τ i) (maskRows β.key τ ρ i A⁻¹ᵀ) := by
  intro j k n
  obtain ⟨b,c,o⟩ := mask_need n
  have h := v.sweep.groups.inverse (show A⁻¹ k (τ j) ≠ 0 from o)
  exact (z.child.contain (h.trans (z.peer u b a c)).symm).symm

theorem source_price (d : Paid ξ β w₀ A 0) (a : ρ.down (τ i))
    (j k : V) (w : (maskRows β.key τ ρ i A⁻¹ᵀ * (β.tip (τ i)).Aᵀ) j k ≠ 0) :
    (β.tip (τ i)).q k ≤ quote τ w₀.output.q j := by
  rw [mask_mul] at w
  obtain ⟨b,c,n⟩ := mask_need w
  have t := z.child.constant (z.peer u b a c)
  rw [← t] at n ⊢
  exact (d _ (z.real b)).row n

end Branch

end
end FastLDMI.Tier.RestorePrice
