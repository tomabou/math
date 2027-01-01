import FastLDMI.Tier.Target.Permit

/-! # Reading restoration leaves every untargeted owner unchanged -/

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


theorem post_forms (v : Zone ξ m δ g w₀ M A) (v' : Zone ξ m l g w₁ N (B*A))
    (u : Aligned g B⁻¹) :
    forms η g σ₀ w₀.extra * B⁻¹ = forms η g σ₀ w₁.extra := by
  rw [forms_mul u,v.extra,v'.extra,Matrix.mul_inv_rev,Matrix.mul_assoc]

theorem idle_same (u : Answer ξ.Q x y M N k p F b B) (a : Idle k (singles ξ.mate) i)
    (A : Matrix V V K) (j : V) : (A*B⁻¹) j i = A j i := by
  simp [Matrix.mul_apply,idle_col (ξ:=ξ) u a,Matrix.one_apply]

theorem idle_dominates (u : Answer ξ.Q x y M N k p F b B)
    (a : Idle k (singles ξ.mate) i) (r : Dominates u₀ x.q A i l) :
    Dominates u₀ y.q (B*A) i l := by
  intro j n
  rw [Matrix.mul_inv_rev,←Matrix.mul_assoc,idle_same u a] at n
  rw [u.price _ (by rw [ξ.mates]; exact a)]
  exact r _ n

namespace Batch
variable (b₀ : Batch ξ s α η D₀ σ₀)
include b₀

theorem restored (v : Zone ξ m δ α.key w₀ M A) (v' : Zone ξ m l α.key w₁ N (B*A))
    (u : Answer ξ.Q w₀.output w₁.output M N (stamp α.key σ₀) (due η σ₀)
      (forms η α.key σ₀ w₀.extra) b B)
    (r : ξ.mate i ≠ i) (h : Covers ξ α D₀ i) :
    Dominates (α.tip i) w₁.output.q (B*A) i 0 := by
  intro j n
  obtain ⟨k,e⟩ := b₀.load.full (h _ (before_nonzero b₀.sound v' r n))
  have t := u.fit
  rw [post_forms v v' (active_align (ξ:=ξ) u (b₀.load.shared _))] at t
  rw [←b₀.value v' e] at n
  have f := t n
  rw [b₀.price e] at f
  omega

theorem no_contact (r : ξ.mate i ≠ i) (d : ¬Covers ξ α D₀ i) :
    Idle (stamp α.key σ₀) (singles ξ.mate) i := by
  intro j n e
  rw [←b₀.load.shared α.key i r] at e
  cases a : σ₀ j with
  | none =>
    rw [stamp_no a,b₀.sound.clean.1 _ (in_singles.mp n)] at e
    exact CleanAway b₀.sound.clean (in_singles.mp n) r e
  | some o =>
    obtain ⟨k,u⟩ := o
    rw [stamp_yes a] at e
    subst k
    exact d (fun _ w => b₀.complete.close (b₀.load.slots a).2 w)

end Batch
end
end FastLDMI.Tier.Target
