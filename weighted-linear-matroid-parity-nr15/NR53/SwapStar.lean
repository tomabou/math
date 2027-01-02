import NR53.SpinBoundary
import NR53.SpinNormal
import NR53.SpinCommute

/-! A boundary pivot transports the entire exposed star, in either direction and in every characteristic. -/
set_option autoImplicit false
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

theorem star_roll (e : Boundary j Y k) (hj : j ∈ L) (hk : k ∈ L)
    (m : x ∈ Submodule.span F (stars F j L)) :
    toggle F Y x ∈ Submodule.span F (stars F k L) := by
  cases e with
  | keep => exact m
  | move k neq =>
    induction m using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    | mem x r =>
      rcases r with rfl | ⟨i,hi,ne,rfl⟩
      · rw [from_empty (by simp [neq])]
        exact Submodule.subset_span (.inr ⟨j,hj,neq,by simp [term,word,basisElt]⟩)
      have z : basisElt F i * basisElt F j = flip F i (flip F j 1) := by
        rw [← show toggle F [i,j] 1 = flip F i (flip F j 1) from rfl,
          from_empty (by simp [ne])]
        simp [term,word,basisElt]
      rw [z,toggle_cons,toggle_cons,show ∀ x : D, toggle F [] x = x from fun _ => rfl,
        exchange neq,exchange ne.symm,map_neg,
        flip_twice,neg_neg]
      by_cases g : i = k
      · subst i
        rw [flip_twice]
        exact Submodule.subset_span (.inl rfl)
      · rw [exchange (Ne.symm g)]
        apply Submodule.neg_mem
        apply Submodule.subset_span
        refine .inr ⟨i,hi,g,?_⟩
        change toggle F [i,k] 1 = _
        rw [from_empty (by simp [g])]
        simp [term,word,basisElt]

theorem Boundary.unroll (e : Boundary j Y k) :
    Boundary k Y.reverse j ∧ (toggle F Y).symm = toggle F Y.reverse := by
  cases e with
  | keep => exact ⟨.keep,rfl⟩
  | move k h => exact ⟨.move _ h.symm,rfl⟩

theorem Boundary.full (e : Boundary j Y k) (hj : j ∈ L) (hk : k ∈ L) :
    (Submodule.span F (stars F j L)).map (toggle F Y).toLinearMap =
      Submodule.span F (stars F k L) := by
  refine le_antisymm (by rintro _ ⟨z,h,rfl⟩; exact star_roll e hj hk h) ?_
  intro y h
  refine ⟨(toggle F Y).symm y,?_,LinearEquiv.apply_symm_apply _ _⟩
  rw [e.unroll.2]
  exact star_roll (e.unroll (F:=F)).1 hk hj h

end Spin

end NR53.Wedge
