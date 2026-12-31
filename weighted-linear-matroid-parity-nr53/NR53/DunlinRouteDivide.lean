import NR53.DunlinPatchFull
import NR53.WideLabUpperFace

/-! Divide a real reversal word into virtual and visible parts in any two duplicate-free orders. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}

variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

theorem split_perm (n₀ : (Y++W).Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (s : Y₀.Nodup) (a : ∀ i, i ∈ Y₀ ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (t : Y₁.Nodup) (b : ∀ i, i ∈ Y₁ ↔ i ∈ Y ∧ i ∈ c.hidden) :
    (Y++W).Perm (Y₁++Y₀) := by
  have m : (Y₁++Y₀).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨t,s,?_⟩
    intro i h j e y
    subst j
    exact ((a i).mp e).2 ((b i).mp h).2
  apply (List.perm_ext_iff_of_nodup n₀ m).mpr
  intro i
  rw [List.mem_append,List.mem_append,b,a,List.mem_append]
  have v : i ∈ W → i ∉ c.hidden := fun x f => u _ x (c.hidden_subset f)
  tauto

theorem split_inverse (p : (Y++W).Perm (Y₁++Y₀)) :
    ∃ u : F, u ≠ 0 ∧ ∀ y, (toggle F (Y++W)).symm (toggle F Y₁ y) =
      u • (toggle F Y₀).symm y := by
  obtain ⟨u,m,a⟩ := (Upper.toggle_perm (F:=F) p).inverse
  refine ⟨u,m,fun y => ?_⟩
  rw [a,Upper.toggle_append]
  change u • (toggle F Y₀).symm ((toggle F Y₁).symm (toggle F Y₁ y)) = _
  rw [LinearEquiv.symm_apply_apply]

end NR53.Wedge.Spin.Deferred.Ledger
