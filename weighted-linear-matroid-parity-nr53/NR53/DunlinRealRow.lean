import NR53.DunlinRouteInclude
import NR53.DunlinBasisRename

/-! The deferred scalar row acts on real pairs before the hidden part is realized. It descends to every compacted address space. -/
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

open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

def row (M : Form F (Fin m → F)) (B₀ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)) :=
  (scalarRow M).comp (E.trans B₀).toLinearMap

theorem row_shrink
    {τ₀ : Reprice.Task (Ordinary.Name p₁ S) t}
    (h : Branched.Represents K J S a₀ (row M B₀ E)) (q : Restart.Maps τ₀ a₀ f)
    (d : Tracks f E G₀) (u : Tracks f B₀ G₁) :
    Branched.Represents K J S (Branched.layout τ₀) (row (M.pull (incl F f)) G₁ G₀) := by
  refine h.rename q (fun z => ?_)
  change vac (M.C (B₀ (E (push (incl F f) z)))) ≠ 0 ↔
    vac ((M.pull (incl F f)).C (G₁ (G₀ z))) ≠ 0
  rw [d,u,M.natural,vac_push]

end NR53.Wedge.Spin.Deferred.Ledger
