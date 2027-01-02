import NR15.Sameness.Compare
import NR53.LapwingWordMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}
set_option maxHeartbeats 310000
theorem Comparable.congruent (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (a : Spin A₀) (b : A₀ 1 = 1) (t : Spin A₁) (q : A₁ 1 = 1)
    (w v : Fin n → F) (e : Ext F (Fin n → F)) :
    tested H₀ w v (A₀ (Wedge.push (colsMap G) e)) = tested H₁ (D *ᵥ w) (D *ᵥ v) (A₁ e) := by
  have k : Pulls D (mat A₁) (mat ((change (ren z.unit)).trans A₀)) := by
    rw [renamed]
    exact z.link
  have j : physical (forestForm H₀ ((change (ren z.unit)).trans A₀)) =
      physical (forestForm H₁ A₁) := (table z.unit (A₀.trans (pairing H₀))).trans z.chart.symm
  have h := test_common (H₀:=H₀) (F₀:=H₁) ((changed (ren z.unit)).chain a) (change_one z.unit b) t q (e:=e) (h:=w) (g:=v) k j
  rw [LinearEquiv.trans_apply,change_apply] at h
  have eq : (ren z.unit).toLinearMap = colsMap G := rfl
  rwa [eq] at h

theorem Comparable.keeps (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (a : Built false α π p s P A₀) (b : Built false β π' p' s Q A₁)
    (t : respects root α) (y : Binary root) (u : Pick α Z)
    (h : tested H₀ w v (A₀ (term F Z.reverse)) ≠ 0) :
    tested H₁ (D *ᵥ w) (D *ᵥ v) (A₁ (term F Z.reverse)) ≠ 0 := by
  have d : Internal (fun i => i ∈ ({j | j ∈ Z.reverse} : Set (Fin n))) G⁻¹ := by
    intro i j e
    have m := internal_inverse z.pair i j e
    apply propext
    simp only [Set.mem_ofPred_eq,List.mem_reverse]
    exact ⟨fun h => pick_contains a t y u h m,fun h => pick_contains a t y u h m.symm⟩
  let f := (tested H₁ (D *ᵥ w) (D *ᵥ v)).comp A₁.toLinearMap
  have e : f (Wedge.push (colsMap (G⁻¹ : Matrix (Fin n) (Fin n) F)) (term F Z.reverse)) ≠ 0 := by
    dsimp only [f, LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [← z.congruent a.operator a.confined.one b.operator b.confined.one,Forest.undo_word z.unit]
    exact h
  exact Forest.pushed_nonzero (u₀:=(tested H₁ (D *ᵥ w) (D *ᵥ v)).comp A₁.toLinearMap)
    d ((List.nodup_reverse).mpr (a.distinct u)) rfl e


end NR15.Sameness
