import NR53.TieLabRetiePack
import NR53.RestitchSync

/-! The separator labels and the old reference basis survive a full empty exchange. No estimate on the omitted entries of the old table is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

section
variable {g : Fin n → Y} {D' : Matrix (Fin n) (Fin n) F}

theorem same_group (v : Internal g D) :
    transport D (onChildren g C) = onChildren g (transport D C) := by
  have m : AgreesOn g (onChildren g C) C := fun _ _ e => onChildren_same e
  have y := (m.transport v).blocks
  rwa [block_id (internal_transport v (only_children g C))] at y

theorem merge_shades (t : Preserves D' (rowBits n a) (rowBits n a))
    (w : Preserves D color (rowBits n a)) : Preserves (D'*D) color (rowBits n a) := by
  intro i j h
  obtain ⟨k,x,y⟩ := mul_trace h
  exact (t _ _ x).trans (w _ _ y)

structure Polished (τ : Reprice.Task X n) (g : Fin n → Y) (a : ℕ)
    (κ : Replace.Packet F) (β : Spin.Structure (Fin n)) (K D : Matrix (Fin n) (Fin n) F)
    (M W : (Fin n → F) →ₗ[F] (Fin n → F)) (π p P : Fin n → ℤ) (color : Fin n → Bool) : Prop where
  table : ChildrenAt τ g a κ β K D M W π p P color
  clean : ∃ J, Footprint true κ β (Recording.label τ) π p (tones n a)
    J (onChildren g (transport D K)) M
  played : Restitch.Played (orderTag n κ) β.zone π

theorem polished (e : ChildrenAt τ g a κ β K D M W π p P color)
    (cost : ∀ i, π i = fees i.val) :
    ∃ D' N, Polished τ g a (next n κ fees) β K D' N W π (price n κ fees) P color := by
  obtain ⟨J,z⟩ := e.book
  obtain ⟨E,N,h,w,l⟩ := pack (color:=rowBits n a) z cost e.signs
  have f := w.map_local e.sub
  have k := h.pull.recover f.1 f.2 (z.map_local e.sub).1
  rw [same_group k,transport_comp] at w
  exact ⟨E*D,N,⟨e.rows,e.toll,e.signs,e.sub,k.comp e.split,h.unit.mul e.unit,
    h.keep.comp e.price,merge_shades h.shade e.sides,h.pull.comp e.link,J,forget w⟩,
    ⟨J,w⟩,l⟩

end

/-! After an empty exchange on the whole chart, the terminal permutation from the heavy-child ranking is already a valid rank array. No axis sorting is required. -/
def rankInput (n : ℕ) (κ : Replace.Packet F) : Heavy.Input :=
  ((κ.1,n),Restitch.masksOf κ)

def keys (n : ℕ) (κ : Replace.Packet F) := (Heavy.run (rankInput n κ)).2.1

theorem numbered (h : Restitch.Played (orderTag n y.tape) β.zone π)
    (cost : ∀ i, π i = y.table.2 i.val) :
    Restitch.Numbered y n (keys n y.tape) := by
  let e := Function.Embedding.refl (Fin n)
  have s : Crop.Slots e (orderTag n y.tape) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have a := h.ordering (x:=y) s (fun i _ => ⟨i,rfl⟩) (fun i _ => (cost i).symm)
  exact ⟨⟨a.inj _ le_rfl,fun i => (Heavy.order n (Restitch.masksOf y.tape)
    y.count).small _ i.isLt⟩,_,a,fun _ _ _ _ v => v⟩

theorem Polished.rank {g : Fin n → Y} (e : Polished τ g a κ β K D M W π p P color)
    (b : ∀ i, π i = fees i.val) (labels : Mem ℕ) :
    Restitch.Numbered (emptyPage n a labels fees κ) n (keys n κ) :=
  numbered (y:=emptyPage n a labels fees κ) e.played b

end NR53.Repair.Actual.Retie
