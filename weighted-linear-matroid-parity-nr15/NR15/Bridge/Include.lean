import NR15.Bridge.Read
import NR53.CropAxes
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

open NR15.Height
variable {J : Type} [DecidableEq J] [Fintype J]
  {H₀ : Form F (J → F)} {p₀ s₀ : J → ℤ}
  {f : (I → F) →ₗ[F] (J → F)} {Z₀ : List J}
  {B₀ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

open NR53.Wedge.Spin.Crop
variable {e : I ↪ J}

theorem tracks (h : Tracks e B₀ B) (a : Spin B₀) (t : B₀ 1 = 1) (b : Spin B) (u : B 1 = 1) :
    (mat B₀).comp (incl F e) = (incl F e).comp (mat B) := by
  apply LinearMap.ext
  intro v
  funext i
  have k := h (gen F v)
  rw [push_gen,unit_gen a t,unit_gen b u,push_gen] at k
  exact congrFun (show mat B₀ (incl F e v) = incl F e (mat B v) by
    simpa only [first_atom] using congrArg firstVec k) i

theorem into_word (F : Type) [Field F] (e : I ↪ J) (X : List I) :
    Wedge.push (incl F e) (term F X) = term F (X.map e) := by
  induction X with
  | nil => exact map_one _
  | cons i l h =>
    change Wedge.push (incl F e) (basisElt F i * term F l) =
      basisElt F (e i) * term F (l.map e)
    rw [map_mul,into,h]

theorem support {v : I → F} {j : J} (u : incl F e v j ≠ 0) :
    ∃ i, e i = j ∧ v i ≠ 0 := by
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    have k : incl F e v (e i) = v i := congrFun (take_incl e v) i
    exact ⟨i,rfl,k.symm ▸ u⟩
  apply (u _).elim
  change (∑ i, axis F (e i) j * v i) = 0
  apply Finset.sum_eq_zero
  intro i _
  have d : j ≠ e i := fun a => h ⟨i,a.symm⟩
  simp [axis,d]

theorem Narrow.up {g : (I → F) →ₗ[F] (I → F)}
    (h : Narrow g p (p₀ ∘ e)) : Narrow ((incl F e).comp g) p p₀ := by
  intro i j u
  obtain ⟨k,rfl,w⟩ := support (e:=e) (v:=g (axis F i)) u
  exact h i k w


end NR15.Bridge
