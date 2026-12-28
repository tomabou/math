import GMP.Cluster.Inorder.Common
import GMP.Cluster.RMQ.Spec

/-!
# Correctness of the constant-time ancestor query
-/

namespace GMP.Cluster.Inorder

open GMP.Cost GMP.Reduction.ArrayCode

theorem answer {N K H : ℕ} {s : Store} (h : Layout s N K H)
    (idx : RMQ.Index K (pos s) (score s) s.2.2.2.2)
    (a : ℕ) (ha : Valid K a) (b : ℕ) (hb : Valid K b) :
    Common s K a b (lca s a b).1 := by
  have ra : Cost.read s.2.2.2.2.1 a 0 = (pos s a,1) := Prod.ext (idx.keys _ ha) rfl
  have rb : Cost.read s.2.2.2.2.1 b 0 = (pos s b,1) := Prod.ext (idx.keys _ hb) rfl
  have va := (order h).maps a ha
  have vb := (order h).maps b hb
  simp only [lca,RMQ.query,Cost.bind,ra,rb,branch,Cost.le]
  by_cases left : pos s a ≤ pos s b
  · obtain ⟨v,best,eq⟩ := idx.readMin va vb left
    simp only [left,decide_true,ite_true,eq]
    exact common h ha hb best
  obtain ⟨v,best,eq⟩ := idx.readMin vb va (le_of_not_ge left)
  simp only [left,decide_false,Bool.false_eq_true,ite_false,eq]
  exact swap (common h hb ha best)

end GMP.Cluster.Inorder
