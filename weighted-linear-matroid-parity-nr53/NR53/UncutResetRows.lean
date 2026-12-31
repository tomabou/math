import NR53.RemapAll

/-! No discarded entries on the row side. At each inverse shear the two classes of coordinates remain disjoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap
open Finset Nested Postorder PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b m n : ℕ} {D : Grid F}
open Wedge Wedge.Spin Skew
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ≃ Fin x.width}
  {i j k : I} {L : Set I} {K A H : Form F (I → F)} {g : ℕ → Form F (I → F)}
  {v : I → F} {α : Spin.Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {π p s : I → ℤ}
namespace Work

def RowZero (x : Work F) (e : I ≃ Fin x.width) (K : Form F (I → F)) :=
  ∀ i, x.bit e i = true → ∀ k, x.bit e k = true → K.val (axis F i) (axis F k) = 0

theorem Guide.row_zero (z : x.Guide e L) (b : x.RowZero e (g 0))
    (f : (x.file e).Follows g) (h : o ≤ x.count) :
    x.RowZero e (g o) := by
  induction o with
  | zero => exact b
  | succ o ih =>
    have q := ih (Nat.le_of_succ_le h)
    obtain ⟨j,_,y,w,r⟩ := z.active _ h
    intro i u k t
    rw [f o h j y w,undone_entry,q _ u _ t]
    by_cases a : x.bit e j = true
    · rw [q j a _ t,q i u _ a];ring
    have p (i) (u : x.bit e i = true) : offset j ((x.file e).col o) i = 0 :=
      Classical.byContradiction fun v => a ((r _ v).trans u)
    rw [p _ u,p _ t];ring

theorem Guide.all_rows (z : x.Guide e L) (b : x.RowZero e K) (v : x.Starts e L K)
    (u : i ∈ L) (t : x.bit e i = true) (q : j ∈ L) (h : o ≤ x.count) :
    x.atStep o (x.loc e i) (x.loc e j) =
      ((x.file e).motion K o).val (axis F i) (axis F j) := by
  have c := (x.file e).follows_motion K
  have p : x.Fits e L x.view ((x.file e).motion K 0) := z.initial v
  rw [z.run p c h _ u t _ q]
  split
  next r => exact (z.row_zero b c h i t j r).symm
  rfl

end Work

end NR53.Contacts.Remap
