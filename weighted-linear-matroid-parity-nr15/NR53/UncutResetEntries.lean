import NR53.ShrinkEdge
import NR53.UncutResetRows

/-! A postorder solve on the physical axes gives the entire congruence rectangle of the archive, including pairs already in contact at a lower node. -/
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

namespace Ordered
variable {Y : Tableau F} {T : Replace.Packet F}

variable {K : Form F (Fin n → F)}

theorem unmasked (h : Flip.Encodes Y.1 (Spin.physical K) (rowBits n d))
    (t : Spin.Kept (orderTag n T).Known m₀ 0 α π q (tones n d) P₀ A₀)
    (c : T.1 = α.nodes) (i j : Fin n) (b : i.val < d) :
    (ordered n d Y T).atStep T.1 i.val j.val =
      Spin.physical ((orderTag n T).motion K T.1) i j := by
  let x := ordered n d Y T
  let a := Equiv.refl (Fin n)
  have p : leafBits n Y = rowBits n d := funext h.color
  have s : x.color a = tones n d := congrArg signs p
  have u : x.Starts a Set.univ K := by
    intro i _ e j _ _
    change Y.1.2.1 i.val = true at e
    rw [h.color] at e
    exact h.row i j e
  rw [← s] at t
  have z := Contacts.Remap.Work.guide (placed h T) t.taped c (Set.subset_univ _)
  have w : x.RowZero a K := by
    intro i li j lj
    change Y.1.2.1 i.val = true at li
    change Y.1.2.1 j.val = true at lj
    rw [h.color] at li lj
    by_contra y
    have k := h.graded i j y
    simp [li,lj] at k
  have y : x.bit a i = true := (h.color i).trans (decide_eq_true b)
  have e := z.all_rows w u (Set.mem_univ _) y (Set.mem_univ j) (le_refl x.count)
  rw [loc,loc] at e
  exact e

end Ordered

end NR53.Branched
