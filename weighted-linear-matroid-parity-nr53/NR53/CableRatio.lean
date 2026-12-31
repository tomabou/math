import NR53.CableSignal

/-! Read the pivot rule, the half-open truncation, and the corresponding inverse map directly from one executed report. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

open Replace Replace.Adaptive

namespace Session
variable (σ : Session F I)

abbrev now (o : ℕ) := σ.inverseAt o (data σ.arg o)

theorem chooseAt (v : o < σ.arg.1.1) :
    σ.address o = Replace.vote σ.arg.1.2.1 (plan σ.arg o) (σ.arg.1.2.2.2 o) (σ.now o) := by
  unfold address
  rw [(σ.done.1 _ v).1]; rfl

theorem updateAt (v : o < σ.arg.1.1) (z : Mem F) (i : I) :
    σ.inverseAt (o+1) z (σ.axes i).val =
    σ.inverseAt o z (σ.axes i).val + σ.inverseAt o z (σ.address o) *
      (σ.result.1.1 o).2 (σ.axes i).val := by
  unfold address inverseAt
  rw [(σ.done.1 _ v).1,Replace.seq]
  rfl

end Session

namespace Signal
variable (g : Signal σ o a)
include g

theorem ratio_at (i : I) : σ.vector o a i =
    if 0 ≤ σ.charge o i - σ.target o ∧ σ.charge o i - σ.target o < 2*σ.duration o
    then σ.uncut o i / σ.uncut o a else 0 := by
  have q := (σ.chooseAt g.valid).symm.trans g.selected
  have u : σ.result.1.1 o =
      ballot (σ.arg.1.2.1,plan σ.arg) σ.arg.1.2.2.2 o (σ.now o) := (σ.done.1 o g.valid).1
  rw [Session.vector,u]
  simp only [ballot,q,tab_in _ _ (σ.axes i).isLt,unit_at,sub_sub_cancel,ratio,window,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_le,
    Nat.cast_ofNat,← g.price]
  rfl

theorem self_at : σ.vector o a a = 1 := by
  simp [g.ratio_at,g.price,g.pos,g.live]

theorem revise (z : Mem F) (i : I) :
    σ.inverseAt (o+1) z (σ.axes i).val =
      σ.inverseAt o z (σ.axes i).val -
        σ.inverseAt o z (σ.axes a).val * offset a (σ.vector o a) i := by
  rw [σ.updateAt g.valid,g.selected,offset,Session.vector]
  ring

end Signal
end Spin

end NR53.Wedge
