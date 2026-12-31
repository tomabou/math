import NR53.CableRise

/-! P.15. Every valid physical preparation supplies the full uncut column conditions. -/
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

set_option maxHeartbeats 1200000 in
theorem Kept.measure_root (a₀ : Kept (Annotated κ σ Δ) r 0 α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (leg : Legal p s A)
    (m : α.Closed Z) (n : Z.Nodup) (v : ∀ i ∈ Z, i ∈ α.zone)
    (b : W.Nodup) (g : ∀ i ∈ W, i ∉ α.zone) (k : weight π Z + weight p W = 0)
    (sel : Exactly Δ α.zone Z) (init : σ.Start Δ 0 α.zone π)
    (d : Regular (corner (physical (forestForm A A₀)) (Z++W))) :
    Kept (Measured κ σ Δ) r 0 α π p s P₀ A₀ := by
  have c := a₀.clean.built
  obtain ⟨X,h,u⟩ := c.ordered m n v
  have l := regular_reorder (K:=forestForm A A₀) d (append_outside v n b g)
    (u.symm.append_right W)
  have e := assembled_regular c (c.distinct h) b g h.belongs l
  obtain ⟨_,f⟩ := (c.reads _ _ _).mpr ⟨X,h,reorder_cost u π,rfl,rfl⟩
  have nz := (root_tight (c.good.sound.bound f).1 leg k e).1
  have pre : Prior σ 0 α.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ.first⟩
  exact (a₀.measure o f nz
    ⟨X,c.distinct h,(fun i => u.mem_iff.trans (sel i)),rfl⟩ init pre).2

end Spin

end NR53.Wedge

namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}

variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

theorem Prepared.measured (a : Prepared x e r α π p s P₀ A₀ A Z W) :
    Kept (Measured (x.archive e) (x.session e) {i | i ∈ Z}) r 0 α π p s P₀ A₀ :=
  (a.tape.annotated a.cross (a.readable.feed a.masks)).measure_root a.odd a.legal a.closed
    a.unique a.leaves a.units a.outside a.tight
    (fun i => ⟨fun h => ⟨a.leaves i h,h⟩,fun h => h.2⟩)
    (a.readable.initial _) a.reg

end NR53.Postorder
