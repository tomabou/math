import NR15.Pane.Cell

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pane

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

theorem filled
    (w : File root c π p s J M L κ α)
    (v : Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀)
    (u : Samples L A₀ (fun i => M (axis F i)) (Reader.blocked c.pin J)) :
    Samples Set.univ A₀ (fun i => mat A₀ (axis F i)) (core L (Reader.blocked c.pin J)) := by
  have a := scope w v
  have q := v.clean.built.confined
  rw [w.zone] at q
  have f : Samples L A₀ (fun i => mat A₀ (axis F i)) (core L (Reader.blocked c.pin J)) := by
    constructor
    · intro i e
      rw [a.on i e]
      exact u.axis_at i e
    intro i e j t
    rw [a.on i e,a.on j t,core,of_apply,ite_eq_left ⟨e,t⟩]
    exact u.pair_at _ e _ t
  have g : Samples Lᶜ (LinearEquiv.refl F _) (fun i => mat A₀ (axis F i))
      (core L (Reader.blocked c.pin J)) :=
    Samples.flat (fun i e => a.off i e) (fun i e j _ => ite_eq_right (fun t => e t.1))
  have r := f.join g q (confined_id _ _) disjoint_compl_right
    (fun _ _ _ e => ite_eq_right (fun t => e t.2))
    (fun _ e _ _ => ite_eq_right (fun t => e t.1))
  rw [Set.union_compl_self] at r
  exact r

def link (a : Fin n → Fin n) (L : Set (Fin n)) (v : Alt K) :=
  matrixForm (core_alt (outside_alt a v) L)

theorem entry (a : Fin n → Fin n) (v : Alt K) (L : Set (Fin n)) (x y : Fin n → F) :
    (link a L v).val x y = x ⬝ᵥ (core L (Middle.outside a K)) *ᵥ y := by
  have b : physical (link a L v) = core L (Middle.outside a K) := by
    ext i j
    exact matrix_at (core_alt (outside_alt a v) L) i j
  rw [Contacts.coordinates,b]

end NR15.Pane
