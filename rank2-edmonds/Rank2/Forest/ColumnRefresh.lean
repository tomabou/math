import Rank2.Forest.ColumnCells

/-! Reuse has a two-bit guard. Its cost is charged for every output
cell, including the cells that need a fresh delayed read. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Canvas
open Space ColumnSheet Internal Charge

variable {m p h w t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J]
    [Field K] [DecidableEq K]
    {A D D' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands D Y e} {u : Stands D' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {g : Gauge K} {x : A K} {C M : Mid m K} {b : Display A Y}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)}
    {y : Bank A (Line m) (Line m)}


omit [Fintype T] in
theorem extra_cost (g : Gauge K) (x : A K) (r : Renovate Y Z e q)
    (l : Stands D Y e) (j : Z.nodes) (i : Site m) :
    ((selectedCell (sheet l) (r.source j) b a c y i).run (height g) x).work ≤
      4+((cell r l b a c y j i).run (height g) x).work := by
  let s := (cell r l b a c y j i).run (height g) x
  refine le_trans (cond_meets (b':=s.peak) (w':=s.work) (y:=s.val)
    (hasCell_ok g x l (r.source j) i) ?_).2.1 ?_
  · simp only [decide_eq_true_eq]
    exact ⟨rfl,le_rfl,le_rfl⟩
  change 3+(1+s.work) ≤ 4+s.work
  omega

def updatedCost (m n v t w k : ℕ) := 4*total m n + patchW m n v t w k

theorem refreshed (r : Renovate Y Z e q)
    (hw : ∀ j, (requested u (some j) \ requested l (r.source j)).card ≤ t)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) :
    Meets ((refresh (sheet l) (sheet u) r.source b a c y).run (height g) x) (packed u M)
      (updatedCost m (Fintype.card (I ⊕ T)) (added Y Z + number (rise Y Z))
        t w (Fintype.card J)) (cellPeak (Fintype.card J) h) := by
  have he := cell_selected r hb ha hc hy hm
  have hp := (patched r hw hb ha hc hy hm).2.1
  have hs : Fintype.card (Cells u) ≤ total m (Fintype.card (I ⊕ T)) := by
    simp only [Cells,Fintype.card_sigma,Fintype.card_coe]
    exact size u
  rw [refresh,run]
  refine ⟨funext fun z => (he z.1 z.2.val).1,?_,Finset.sup_le fun i _ =>
    (he i.1 i.2.val).2.2⟩
  let old := fun z : Cells u => ((cell r l b a c y z.1 z.2.val).run (height g) x).work
  let new := fun z : Cells u =>
    ((selectedCell (sheet l) (r.source z.1) b a c y z.2.val).run (height g) x).work
  change (∑ z, (new z + 2)) ≤ _
  apply le_trans (b:=∑ z, (4 + (old z+2)))
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [←Nat.add_assoc]
    exact Nat.add_le_add_right (extra_cost g x r l z.1 z.2.val) 2
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Nat.mul_comm _ 4]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hs) hp

end Canvas
end Rank2.Forest
