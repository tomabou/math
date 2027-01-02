import NR53.CropAxes

/-! The smaller forest retains exactly the original pairs and all positive nodes, in order. Only isolated external axes may disappear. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

section

inductive Frame (e : J ↪ I) : Structure I → Structure J → Prop
  | void : Frame e .void .void
  | pair (j i : J) : Frame e (.pair (e j) (e i)) (.pair j i)
  | merge {α β : Structure I} {γ δ : Structure J} :
      Frame e α γ → Frame e β δ → Frame e (.merge α β) (.merge γ δ)
  | raise {α : Structure I} {γ : Structure J} (l : ℤ) :
      Frame e α γ → Frame e (.stretchBy l α) (.stretchBy l γ)

namespace Frame
variable (c : Frame e α α')
include c

theorem nodes : α'.nodes = α.nodes := by
  induction c <;> simp_all [Structure.nodes]

theorem zone : e ⁻¹' α.zone = α'.zone := by
  induction c with
  | void => rfl
  | pair =>
    ext i
    simp [Structure.zone,e.injective.eq_iff]
  | merge _ _ a b =>
    rw [Structure.zone,Structure.zone,Set.preimage_union,a,b]
  | raise _ _ v => exact v

theorem mem : i ∈ α'.zone ↔ e i ∈ α.zone := by rw [← c.zone];rfl

theorem together : α'.together i j ↔ α.together (e i) (e j) := by
  induction c with
  | void => rfl
  | pair => simp [Structure.together,e.injective.eq_iff]
  | merge _ _ a b => simp only [Structure.together,a,b]
  | raise _ d _ => exact and_congr d.mem d.mem

theorem uniform (h : α.uniform s) : α'.uniform (s ∘ e) := by
  induction c with
  | void => trivial
  | pair => exact h
  | merge _ _ a b => exact ⟨a h.1,b h.2⟩
  | raise _ _ v => exact v h

theorem pairs {R : I → I → Prop} {T : J → J → Prop} (h : α.Pairs R)
    (u : ∀ i j, R (e i) (e j) → T i j) : α'.Pairs T := by
  induction c with
  | void => trivial
  | pair => exact u _ _ h
  | merge _ _ a b => exact ⟨a h.1,b h.2⟩
  | raise _ _ v => exact v h

theorem apart (d : Frame e β β') (h : Disjoint α.zone β.zone) :
    Disjoint α'.zone β'.zone :=
  Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp h (c.mem.mp x) (d.mem.mp y)

end Frame

end

/-! Correspondence of physical records after deleting unused singleton pairs and moving all retained axes to their designated addresses. -/
structure Slots (e : J ↪ I) (κ : Archive F I) (φ : Archive F J) : Prop where
  length : φ.count = κ.count
  zone : ∀ o < κ.count, ∀ i, φ.zone o i ↔ κ.zone o (e i)
  time : ∀ o < κ.count, (φ.flags o).2.2.2.1 = (κ.flags o).2.2.2.1
  price : ∀ o < κ.count, (φ.flags o).2.2.1 = (κ.flags o).2.2.1
  pin : ∀ o < κ.count, ∀ j, (κ.flags o).1 = (κ.axes (e j)).val → (φ.flags o).1 = (φ.axes j).val
  row : ∀ o < κ.count, ∀ i, φ.col o i = κ.col o (e i)

theorem Slots.known (q : Slots e κ φ) (g : Frame e α α')
    (t : κ.Known (o+α.nodes) α.zone π p s l (e j) v B) (G : E ≃ₗ[F] E) :
    φ.Known (o+α'.nodes) α'.zone (π ∘ e) (p ∘ e) (s ∘ e) l j (v ∘ e) G := by
  rw [g.nodes]
  refine ⟨t.valid.trans_eq q.length.symm,fun i => ?_,(q.time _ t.valid).trans t.time,
    (q.price _ t.valid).trans t.base,q.pin _ t.valid _ t.pin,?_⟩
  · rw [q.zone _ t.valid,t.area,g.mem]
  funext i
  rw [q.row _ t.valid,t.row]
  rfl

end NR53.Wedge.Spin.Crop
