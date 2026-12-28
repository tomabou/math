import GMP.Refresh.Contact
import GMP.Refresh.Compatible
import GMP.Time.Search.Side

/-!
# Looking up a current entry with four rank comparisons
-/

namespace GMP.Refresh

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP UMP.Augment UMP.Cover

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {s t : UMP.Selection m} {Z W : Finset (Fin n)} {x y : Node n m}

theorem dictionary (b : Completed G.matrix s W) :
    Tour.Dictionary G (onTree s W) (Tour.canonicalName s W) b.basis := by
  have act (i : UMP.Dictionary.Index s W) : chosen s W (node s W i) = true :=
    (selected _).mpr ⟨i,rfl⟩
  have col (i : UMP.Dictionary.Index s W) : Ground W (node s W i) :=
    chosen_ground (Finset.Subset.refl _) (act i)
  refine ⟨?_,?_,Tour.canonicalName_inj _ _,?_,?_⟩
  · intro i
    rw [← edgeNo_node]
    exact (col i).bound
  · intro i
    rw [← edgeNo_node,onTree_at,act]
  · intro j hj yes
    have bound : j+1 < Tree.capacity n m := by unfold Tree.capacity; omega
    have numE := num_decode (n := n) (m := m) (Nat.succ_pos j) bound
    obtain ⟨i,eq⟩ := (selected _).mp (show chosen s W (Names.decode n m (j+1)) = true from yes)
    exact ⟨i,by rw [← edgeNo_node,eq,edgeNo,numE]; omega⟩
  intro i
  rw [← edgeNo_node,← (col i).column,columns_node (Finset.Subset.refl W) b]

abbrev endsOf (x : Node n m) := endAt n (edgeNo x)

variable {rot rank : ℕ → ℕ}

/-- Only the membership bits and the rank order are read. -/
theorem displayed (sub : W ⊆ Z) (b : Completed G.matrix s W)
    (r : Tour.Realizes G (onTree s W) rot rank)
    (row : chosen s W x = true) (col : chosen s W y = false) (g : Ground Z y) :
    panel G Z b x y =
    Tour.coord rank (endsOf x false) (endsOf x true) (endsOf y false) (endsOf y true) := by
  obtain ⟨i,rfl⟩ := (selected _).mp row
  rw [(panel_frame sub b).row i y col,g.column,
    ← (dictionary b).matrix r i _ g.bound,← edgeNo_node]

def branch (row : chosen s W x = true) : Branch n m (onTree s W) :=
  ⟨edgeNo x,(chosen_ground (Finset.Subset.refl _) row).bound,(onTree_at _).trans row⟩

theorem physical_cut (sub : W ⊆ Z) (b : Completed G.matrix s W)
    (r : Tour.Realizes G (onTree s W) rot rank)
    (row : chosen s W x = true) (col : chosen s W y = false) (g : Ground Z y) :
    (tree r).Uses (endsOf y false) (endsOf y true) (branch row) ↔ panel G Z b x y ≠ 0 := by
  rw [tree_uses,displayed sub b r row col g]
  rfl

end GMP.Refresh
