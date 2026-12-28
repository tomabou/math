import GMP.Cluster.Read

/-!
# Read-only certification of cluster queries
-/

namespace GMP.Cluster

open GMP.Cost

variable {F : Type} [Field F] [DecidableEq F]

theorem exprLeaf : Expr F (fun z : Store × ℕ => leaf z.1 z.2) := by certify_cost

theorem exprVertex : Expr F (fun z : Store × ℕ => vertex z.1 z.2) := by certify_cost

theorem exprLinks : Expr F (fun z : Store × ℕ => links z.1 z.2) := by certify_cost

theorem exprMark : Expr F (fun z : Store × ℕ => mark z.1 z.2) := by certify_cost

theorem exprPath : Expr F (fun z : Store × ℕ × ℕ × ℕ => path z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  certify_cost

theorem exprTreeNode : Expr F (fun z : Store × ℕ => treeNode z.1 z.2) := by certify_cost

theorem exprLeafNode : Expr F (fun z : Store × ℕ => leafNode z.1 z.2) := by certify_cost

theorem exprRoot : Expr F root := by certify_cost

theorem exprSpan : Expr F (fun z : Store × ℕ × ℕ => span z.1 z.2.1 z.2.2) := by
  certify_cost

theorem exprBelow : Expr F (fun z : Store × ℕ × ℕ => below z.1 z.2.1 z.2.2) := by
  certify_cost

theorem exprLca : Expr F (fun z : Store × ℕ × ℕ => lca z.1 z.2.1 z.2.2) := by
  certify_cost

end GMP.Cluster
