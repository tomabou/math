import GMP.Refresh.Ground

/-!
# Agreement with the initial HI matrix
-/

namespace GMP.Refresh

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP UMP.Augment UMP.Cover

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {s t : UMP.Selection m} {Z W : Finset (Fin n)} {x y : Node n m}

noncomputable def panel (G : Instance (Fin n) (Fin m)) (Z : Finset (Fin n))
    (b : Completed G.matrix s W) :=
  kernel (columnsAt G Z) (chosen s W) (node s W) b.basis

theorem panel_frame (sub : W ⊆ Z) (b : Completed G.matrix s W) :
    Frame (panel G Z b) (columnsAt G Z) (chosen s W) (node s W) b.basis :=
  framed (node_inj _ _) (columns_node sub b) selected

abbrev setup (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) :=
  Matrix.of (Physical.bit (Change.baseAt G s))

open UMP.HI.Reverse

theorem padded_row (b : Completed G.matrix s Z) (i : UMP.Dictionary.Index s Z)
    (y : Node n m) : padded b (2*m+n+1) (node s Z i) y =
    if chosen s Z y then 0 else b.basis.coord i (columnsAt G Z y) := by
  rcases y with ⟨j,d⟩|v|a
  · rcases i with ⟨i,c⟩|v
    · simp only [node,padded,i.property,dite_true,chosen,decide_eq_true_eq,columnsAt]
      rfl
    · simp only [node,padded,v.property,dite_true,chosen,decide_eq_true_eq,columnsAt]
      rfl
  · by_cases hv : v ∈ Z
    · rcases i with ⟨_,_⟩|_ <;> simp [node,padded,chosen,hv]
    rcases i with ⟨_,_⟩|_ <;> simp [node,padded,chosen,columnsAt,hv]
  rcases i with ⟨_,_⟩|_ <;> simp [node,padded,chosen,columnsAt]

theorem padded_off (b : Completed G.matrix s Z) (off : chosen s Z x = false)
    (y : Node n m) : padded b (2*m+n+1) x y = 0 := by
  rcases x with ⟨i,c⟩|v|a <;> rcases y with ⟨_,_⟩|_|_ <;>
    simp [chosen] at off <;> simp [padded,off]

theorem initial_entry (b : Completed G.matrix s (Blocks.active G.matrix s))
    (x y : Node n m) : Change.baseAt G s x y =
      direct (columnsAt G (Blocks.active G.matrix s)) (chosen s (Blocks.active G.matrix s)) (node s _) b.basis x y := by
  rw [Change.baseAt,chartAt_eq b]
  cases hx : chosen s (Blocks.active G.matrix s) x
  · rw [padded_off b hx,direct_off selected hx]
  obtain ⟨i,rfl⟩ := (selected _).mp hx
  rw [padded_row b,direct_named (node_inj _ _)]

theorem initial_eq (b : Completed G.matrix s (Blocks.active G.matrix s)) :
    setup G s = panel G (Blocks.active G.matrix s) b := by
  ext x y
  rw [setup,Matrix.of_apply,panel,kernel,Matrix.of_apply,
    ← initial_entry b,← initial_entry b]
  have one : Change.baseAt G s x y = 0 ∨ Change.baseAt G s y x = 0 := by
    cases hx : chosen s (Blocks.active G.matrix s) x with
    | false => exact .inl (by rw [initial_entry b,direct_off selected hx])
    | true => exact .inr (by rw [initial_entry b,direct,ite_eq_left hx])
  apply (show ∀ a b : Bit, (a ≠ 0 ↔ b ≠ 0) → a = b by decide)
  rw [Physical.bit_ne,HI.Adj]
  rcases one with eq | eq <;> simp [eq]

theorem initial_frame (b : Completed G.matrix s (Blocks.active G.matrix s)) :
    Frame (setup G s) (columnsAt G (Blocks.active G.matrix s)) (chosen s (Blocks.active G.matrix s))
      (node s _) b.basis := by
  rw [initial_eq b]
  exact panel_frame (Finset.Subset.refl _) b

end GMP.Refresh
