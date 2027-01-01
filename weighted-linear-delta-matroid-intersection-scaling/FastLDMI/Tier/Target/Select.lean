import FastLDMI.Tier.Target.Use

/-! # Pullback of all active old readings to their original coordinates -/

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


def takeRows (u : Slots V) (h : V) : Matrix V V K :=
  Matrix.of fun i j => if u i = some (h,j) then 1 else 0

theorem take_need (e : takeRows (K:=K) σ₀ h i j ≠ 0) : σ₀ i = some (h,j) :=
  by_contra fun r => e (if_neg r)

theorem taken (a : σ₀ i = some (h,j)) (X : Matrix V V K) (t : V) :
    (takeRows (K:=K) σ₀ h * X) i t = X j t := by
  simp [takeRows,Matrix.mul_apply,a]

theorem empty_row (a : σ₀ i = none) (X : Matrix V V K) (t h : V) :
    (takeRows (K:=K) σ₀ h * X) i t = 0 := by
  simp [takeRows,Matrix.mul_apply,a]

theorem undo_forms (v : Zone ξ m δ α.key w₀ M A) :
    forms η α.key σ₀ w₀.extra * A = forms η α.key σ₀ ξ.reads := by
  rw [forms_mul v.sweep.groups,v.extra,Matrix.mul_assoc,nonsing_inv_mul _ v.sweep.unit,
    Matrix.mul_one]

theorem single_column (z : Sound ξ s α) (a : ξ.mate j ≠ j) (r : ξ.mate i = i) (h : V) :
    (α.tip h).A j i = 0 := by
  have e : j ≠ i := fun t => a (t.symm ▸ r)
  rw [(Track.fixed (z.path h)).col _ r,Matrix.one_apply,if_neg e]

namespace Batch
variable (b₀ : Batch ξ s α η D₀ σ₀)
include b₀

theorem source (h : V) : Rows ξ.mate (takeRows (K:=K) σ₀ h) := by
  intro i j n
  have w := take_need n
  exact ⟨(b₀.load.slots w).1,(b₀.complete.consume b₀.load w).axis⟩

theorem fits (h : V) : Weak.Compatible (due η σ₀) (α.tip h).q
    (takeRows (K:=K) σ₀ (α.key h)) := by
  intro i j n
  rw [b₀.price (take_need n)]
  omega

theorem rows_match (u : ξ.mate h ≠ h) (i j : V)
    (a : stamp α.key σ₀ i = α.key h) (w : stamp α.key σ₀ j = α.key h) :
    (takeRows (K:=K) σ₀ (α.key h) * (α.tip h).A) i j = forms η α.key σ₀ ξ.reads i j := by
  cases e : σ₀ i with
  | none => rw [empty_row e];simp [forms,e]
  | some o =>
    obtain ⟨y,t⟩ := o
    rw [stamp_yes e] at a
    subst y
    rw [taken e]
    have t₀ := (b₀.complete.consume b₀.load e).axis
    by_cases r : ξ.mate j = j
    · have x : α.key h ≠ α.key j := fun v => real_group b₀.sound.clean u v r
      rw [single_column b₀.sound t₀ r]
      simp [forms,e,x]
    have d := (b₀.load.shared α.key j r).trans w
    rw [forms_yes e d.symm,←d,b₀.frame.rows j t r t₀,b₀.sound.constant d]

end Batch
end
end FastLDMI.Tier.Target
