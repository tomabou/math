import NR53.RestitchPriority
import NR53.PostReturn

/-! Keep the choice evidence for every recorded pivot of the executed postorder session. Empty parts occupy no indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {b : Bool} {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}

def Appears (σ : Session F (Fin n)) (k : ℕ) (L : Set (Fin n)) :=
  ∃ X, X ⊆ L ∧ ∃ π q s l j v B, j ∈ X ∧ WrittenAt σ k X π q s l j v B

theorem Appears.more (e : Appears σ k X) (h : X ⊆ L) : Appears σ k L := by
  obtain ⟨Y,t,m⟩ := e
  exact ⟨Y,t.trans h,m⟩

theorem occurs (w : Spin.Taped (WrittenAt σ) b o α π q s P₀ B)
    (a : o ≤ k) (h : k < o+α.nodes) : Appears σ k α.zone := by
  induction w with
  | void => simp [Structure.nodes] at h;omega
  | pair => simp [Structure.nodes] at h;omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ u v =>
    rw [Structure.nodes,← Nat.add_assoc] at h
    by_cases t : k < o+α.nodes
    · exact (u a t).more Set.subset_union_left
    exact (v (Nat.le_of_not_gt t) h).more Set.subset_union_right
  | @raise o α _ _ _ _ _ _ _ _ _ _ _ _ y _ _ _ _ _ _ e u =>
    rw [Structure.nodes,← Nat.add_assoc] at h
    by_cases t : k < o+α.nodes
    · exact u a t
    rw [show k = o+α.nodes by omega]
    exact ⟨_,Set.Subset.rfl,_,_,_,_,_,_,_,y,e⟩
  | adjust _ _ _ u => exact u a h

def Played (κ : Archive F (Fin n)) (L : Set (Fin n)) (π : Fin n → ℤ) :=
  ∃ (D : Postorder.Job F) (g : Fin n ≃ Fin D.width), κ = D.next g ∧
    (∀ i ∈ L, (D.session g).charge 0 i = π i) ∧
    ∀ k < D.count, Appears (D.session g) k L

theorem played (w : Spin.Kept (WrittenAt (D.session g)) b 0 α q s π P₀ B)
    (c : D.count = α.nodes) {r : Fin n → ℤ}
    (y : ∀ i ∈ α.zone, (D.session g).charge 0 i = r i) :
    Played (D.next g) α.zone r :=
  ⟨_,_,rfl,y,fun _ e => occurs w.taped (Nat.zero_le _) (by rwa [zero_add,← c])⟩

end NR53.Branched.Restitch
