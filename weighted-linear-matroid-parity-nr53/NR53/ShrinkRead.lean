import NR53.ShrinkSlots
import NR53.ShrinkEdge

/-! After projection, the supplied postorder coefficients and leaf cells produce contacts in the very same order as the projected operators. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {x : Shrink F} {e : Fin m ↪ Fin n} {a : Addresses}
  {s : Fin n → Bool} {i j k : Fin m} {C : Matrix (Fin n) (Fin n) F}
  {π q : Fin n → ℤ} {m₀ : Bool} {α : Spin.Structure (Fin n)}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
variable {B : Form F (Fin m → F)} {b : Fin m → ℤ} {t₀ : Replace.Packet F} {y : Tableau F}
  {V : Set (Fin m)} {R : Mem (Grid F)} {D : Grid F}
open Front

open Spin.Crop

set_option maxHeartbeats 1000000 in
theorem Assign.rebuild (u : Assign x.1 e s) (f : Flip.Encodes x.2.1.1 C s)
    (m₁ : α.zone ⊆ Set.range e)
    (t : Spin.Kept (orderTag n x.2.2).Known m₀ 0 α (leafFees n x.2.1) q (signs s) P₀ A₀)
    (c : x.count = α.nodes) (b₁ : Spin.Blank α H₀)
    (v : Spin.physical (Spin.forestForm H₀ A₀) = C) :
    ∃ α' Q₀ G, Frame e α α' ∧
      Spin.Routed (orderTag m x.archive) (StoredAt m x.rows x.order.result)
        m₀ 0 α' (leafFees m x.table) (q ∘ e) (tones m x.rows) Q₀ G ∧
      Tracks e A₀ G ∧
      StoredAt m x.rows x.order.result x.count Set.univ (H₀.pull (incl F e)) := by
  obtain ⟨β,Q,G,y,k,_,a⟩ := restrict_forest u.slots t m₁ (sign_odd _)
  have p := u.board f
  rw [u.rows_first] at p
  have w : signs s ∘ e = tones m x.rows := by
    change signs (s ∘ e) = _
    rw [u.rows_first];rfl
  rw [w,← u.fees] at k
  have g : x.archive.1 = β.nodes := c.trans y.nodes.symm
  have h := Ordered.read p k g (y.blank b₁) ((a.physical H₀).trans
    (congrArg (fun B => Matrix.submatrix B e e) v))
  rw [u.ordered_eq]
  exact ⟨_,_,_,y,h.1,a,h.2⟩

end NR53.Branched
