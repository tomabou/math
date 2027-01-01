import Tiny

/-!
Constant grids for tests on at most five blocks.

Compress before applying the univariate degree bound. For a proposed
new interaction include its two endpoints but change only the other
blocks. A separate one-parameter search preserves all old interactions.
-/
open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type} [Field F] {S T : I → Prop} {grid : Finset F}

theorem cut_grid [Fintype (Subtype T)]
    {P : (I → F) → Prop} {Q : (Subtype T → F) → Prop}
    (sub : ∀ ⦃i⦄, S i → T i)
    (eqv : ∀ x, On T x → (P x ↔ Q (fun i => x i.val)))
    {d : ℕ} (b : Budget d Q) (big : d < grid.card) :
    Reach S P ↔ GridReach grid S P := by
  classical
  refine ⟨?_,GridReach.reach⟩
  rintro ⟨x,on,px⟩
  have r : Reach (fun i : Subtype T => S i.val) Q :=
    ⟨fun i => x i.val,fun i => on i.val,(eqv x (on.mono sub)).mp px⟩
  obtain ⟨u,⟨ou,gu⟩,qu⟩ := (b.onGrid big).mp r
  let y : I → F := fun i => if h : T i then u ⟨i,h⟩ else 0
  have sy : On S y := by
    intro i ni
    by_cases hi : T i
    · exact (dif_pos hi).trans (ou ⟨i,hi⟩ ni)
    · exact dif_neg hi
  refine ⟨y,⟨sy,?_⟩,(eqv y (sy.mono sub)).mpr ?_⟩
  · intro i si
    simpa only [y,dif_pos (sub si)] using gu ⟨i,sub si⟩ si
  · have e : (fun i : Subtype T => y i.val) = u := by
      funext i
      exact dif_pos i.property
    rwa [e]

theorem support_card [DecidableEq I] (W : List I) [Fintype (Subtype (support W))] :
    Fintype.card (Subtype (support W)) ≤ W.length := by
  let f : Subtype (support W) → ↥W.toFinset := fun i => ⟨i.val,List.mem_toFinset.mpr i.property⟩
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun i : ↥W.toFinset => i.val) eq)
  have le := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at le
  exact le.trans (List.toFinset_card_le W)

namespace Net
variable [Fintype I] {p : Net I F} {W : List I}

theorem tiny_scalar (big : 42 ≤ grid.card) (short : W.length ≤ 5) :
    p.N (support W) ↔ GridReach grid (support W) p.ScalarTest := by
  classical
  apply cut_grid (T := support W) (fun _ u => u) (fun _ => p.cut_ScalarTest)
    (p.cut (support W)).budget_h
  have le := (support_card W).trans short
  unfold dim
  omega

variable [DecidableEq I]

theorem tiny_edge (big : 42 ≤ grid.card) (short : W.length ≤ 3) (i j : I) :
    p.E (support W) i j ↔ GridReach grid (support W) (p.EdgeTest i j) := by
  classical
  let T := support (i :: j :: W)
  let a : Subtype T := ⟨i,by simp [T,support]⟩
  let b : Subtype T := ⟨j,by simp [T,support]⟩
  have sub : ∀ ⦃k⦄, support W k → T k := by
    intro k h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  apply cut_grid sub (fun _ on => p.cut_EdgeTest on a b) ((p.cut T).budget_H a b)
  have le : Fintype.card (Subtype T) ≤ 5 := (support_card (i :: j :: W)).trans (by
    simp only [List.length_cons]
    omega)
  unfold dim
  omega

theorem edge_line (big : gridLimit I < grid.card) {i j : I} {y : I → F}
    (edge : p.EdgeTest i j y) :
    ∃ t ∈ grid, p.Guard (t • y) ∧ p.EdgeTest i j (t • y) := by
  have g := p.budget_guard 0 y 0 (by simpa using p.guard_zero)
  have a := p.budget_H i j 0 y 1 (by simpa using edge)
  simp only [zero_add] at g a
  exact (g.and a).find (lt_of_le_of_lt (by simp only [gridLimit,edgeCost]; omega) big)

end Net
end SymbolicRank
