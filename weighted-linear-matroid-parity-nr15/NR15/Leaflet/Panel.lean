import NR15.Span.Bound
import NR15.Tier.WaShared
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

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

def emit {X : Type} (d : X) (f : Fin n → X) : Mem X :=
  fun i => if e : i < n then f ⟨i,e⟩ else d

theorem apply_emit {X : Type} (d : X) (f : Fin n → X) (i : Fin n) :
    emit d f i.val = f i := by rw [emit,dite_eq_left i.isLt]

def layer (a : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (L : Set (Fin n)) : Roll.Layer F :=
  (((n,0),emit 0 (fun i => (a i).val),fun _ _ => 0,fun _ => 0),
    emit 0 p,emit (blankPile F) fun i => if i ∈ L then h i else blankPile F)

def book (a : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (L : Set (Fin n)) := Collect.extract (layer a p h L)

theorem seen (u : ∀ i, i ∈ L ↔ a i ∈ S) (p : Fin n → ℤ) (h : Fin n → Pile F) :
    Covers (layer a p h L) a p h S := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i _
    simp only [layer,apply_emit]
  · intro i _
    simp only [layer,apply_emit]
  · intro i g
    simp only [layer,apply_emit,ite_eq_left ((u i).mpr g)]
    exact Pile.Same.refl _
  intro i g
  simp only [layer,apply_emit,ite_eq_right (mt (u i).mp g)]
  rfl

theorem shelf (m : Shelf s p h i L P) (q : Set.EqOn p' p L) :
    ∃ Q, Shelf s p' h i L Q := by
  cases m with
  | flat w t u _ => exact ⟨_,.flat w t u rfl⟩
  | high w t u l y x z a v k =>
    exact ⟨_,.high w t u l (fun j z₀ => (q z₀).trans (y j z₀)) x z a v k⟩


end NR15.Leaflet
