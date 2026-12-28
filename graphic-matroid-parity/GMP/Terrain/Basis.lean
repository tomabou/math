import GMP.Near.Contact.Index
import GMP.Time.Search.Roots

/-!
# Comparing two preorder charts for the same forest

The search contracts allow different traversal orders. We first prove
that every active row has the same fundamental cut in both charts,
even when the endpoints of the corresponding intervals differ.
-/

namespace GMP.Terrain

open GMP.Tour GMP.Tour.Embedded

variable {n m i : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {a b : Array Tree.Row} {I J : ℕ × ℕ}

theorem same_tree (hs : UMP.Independent G.matrix s) (x : Tree.Chart G s a)
    (y : Tree.Chart G s b) : chartOn a = chartOn b := by
  funext j
  by_cases inside : j < 2*m+n
  · apply Bool.eq_iff_iff.mpr
    rcases edge_cases inside with ⟨e,rfl⟩|⟨v,rfl⟩
    · exact ((embedded x).ordinary e).trans ((embedded y).ordinary e).symm
    · exact ((embedded x).active v).trans (((Search.Roots.chart_active x hs v).symm).trans
        ((Search.Roots.chart_active y hs v).trans ((embedded y).active v).symm))
  rw [chartOn,chartOn,x.aux _ (by omega),y.aux _ (by omega)]

private theorem agree {P Q R S : Prop} (flip : (¬ (P ↔ Q)) ↔ ¬ (R ↔ S)) :
    (P ↔ R) ↔ (Q ↔ S) := by
  tauto

theorem same_cut (x : Tree.Chart G s a) (y : Tree.Chart G s b)
    (tree : chartOn a = chartOn b) (left : Tree.row a i = (true,I))
    (right : Tree.row b i = (true,J)) (v : Fin n) :
    Tree.inside I (x.rank v).val ↔ Tree.inside J (y.rank v).val := by
  obtain ⟨e,_,first,cut⟩ := x.certificate left
  obtain ⟨f,_,second,cut'⟩ := y.certificate right
  have eq : f = e := Nat.succ.inj (second.symm.trans first)
  subst f
  rw [← tree] at cut'
  let P := fun j => sideOf x I j ↔ sideOf y J j
  have step : ∀ j < 2*m+n, chartOn a j = true →
      (P (home G (arc (n+1) j false)) ↔ P (home G (arc (n+1) j true))) :=
    fun j hj live => agree ((cut _ hj live).trans (cut' _ hj live).symm)
  have zero : P n := iff_of_false (sideOf_top x I) (sideOf_top y J)
  rw [← sideOf_at,← sideOf_at]
  exact (embedded x).connected (chart := x) P step n (Nat.lt_succ_self _)
    v.val (Nat.lt_succ_of_lt v.isLt) zero

theorem active (x : Tree.Chart G s a) (tree : chartOn a = chartOn b)
    (left : Tree.row a i = (true,I)) : (Tree.row b i).1 = true := by
  obtain ⟨e,_,eq,_⟩ := x.certificate left
  rw [eq] at left ⊢
  change chartOn b e = _
  rw [← tree]
  exact congrArg Prod.fst left

end GMP.Terrain
