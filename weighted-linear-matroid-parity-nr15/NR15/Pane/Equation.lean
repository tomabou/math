import NR15.Pane.Fill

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

theorem core_apply (L : Set (Fin n)) (K : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    core L K i j = if i ∈ L ∧ j ∈ L then K i j else 0 := rfl

theorem equation
    (r₀ : Roots root c.pin χ p c.pole K M)
    (b : Handoff.Inside L c.pin)
    (w : File root c π p s (Uncut.change K M) M L κ α)
    (v : Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀)
    (u : Samples L A₀ (fun i => M (axis F i)) (Reader.blocked c.pin (Uncut.change K M))) :
    physical (forestForm (link c.pin L r₀.alt) A₀) = core L (Uncut.change K M) := by
  have m := scope w v
  ext i j
  rw [(filled w v u).project v.clean.built.confined.one _ (Set.mem_univ _) (Set.mem_univ _),
    entry,core_apply,core_apply]
  by_cases g : i ∈ L ∧ j ∈ L
  · rw [ite_eq_left g,ite_eq_left g,m.on i g.1,m.on j g.2]
    have y := (r₀.localMap i).local_eq (A:=core L (Middle.outside c.pin K))
      (B:=Middle.outside c.pin K) (r₀.localMap j)
      (fun _ t _ z => ite_eq_left ⟨(b _ _ t).mpr g.1,(b _ _ z).mpr g.2⟩)
    have eq := restore_entry r₀.view (fun _ _ e => ite_eq_left e)
      (outside_alt _ r₀.alt) i j
    have q : physical (matrixForm (outside_alt c.pin r₀.alt)) = Middle.outside c.pin K := by
      ext x y; exact matrix_at (outside_alt c.pin r₀.alt) x y
    rw [Contacts.coordinates,q] at eq
    rw [y]
    exact eq
  rw [ite_eq_right g,ite_eq_right g,add_zero]
  by_cases z : i ∈ L
  · have y : j ∉ L := fun u => g ⟨z,u⟩
    rw [m.off j y]
    have t : core L (Middle.outside c.pin K) *ᵥ axis F j = 0 := by
      ext x
      rw [Matrix.mulVec,dot_axis,core,of_apply,ite_eq_right (fun e => y e.2)]
      rfl
    rw [t,dotProduct_zero]
  rw [m.off i z,axis_dot]
  have r : core L (Middle.outside c.pin K) i = 0 := by
    ext j
    exact ite_eq_right (fun e => z e.1)
  rw [mulVec,r,zero_dotProduct]

end NR15.Pane
