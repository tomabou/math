import GMP.Tree.Adjacency
import GMP.Structures.Auto

/-!
# Ownership and scalar operations in the adjacency-list construction
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

variable {F : Type} [Field F] [DecidableEq F]

abbrev LinkArgs := ℕ × ℕ × ℕ × ℕ

theorem checkedLink : Checked F (fun z : LinkArgs × Links =>
    link z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  unfold link
  apply letChecked
  · certify_cost
  have first : Checked F (fun z : (LinkArgs × Links) × ℕ =>
      Cost.edit (((z.1.1.2.1,z.1.1.1),z.1.2.2),z.1.2.1) z.1.1.1
        (z.1.1.2.2.1,z.1.1.2.2.2,z.2)) := by certify_cost
  have second : Checked F (fun z : ((ℕ × ℕ) × Array ℕ) × Array Arc =>
      Cost.edit (z.2,z.1.2) z.1.1.1 z.1.1.2) := by certify_cost
  exact .pipe first second

abbrev PairArgs := ℕ × ℕ × ℕ × ℕ × ℕ

theorem checkedPairLinks : Checked F (fun z : PairArgs × Links =>
    pairLinks z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2) := by
  have mv : Move F (fun z : PairArgs × Links =>
      ((z.1.2.1,z.1.2.2.2.1,z.1.2.2.1,z.1.2.2.2.2),
        (z.1.1,z.1.2.2.1,z.1.2.2.2.1,z.1.2.2.2.2),z.2)) := by certify_cost
  exact .pipe (.input mv (.frame checkedLink)) checkedLink

theorem checkedAddEdge {E : Type} {b : E → Outer.Board} (hb : View F b) :
    Checked F (fun z : ℕ × E × Links => keep z.2.1 (addEdge (b z.2.1) z.1 z.2.2)) := by
  unfold addEdge
  apply branchKeep
  · have p : Expr F (fun z : Outer.Board × ℕ => picked z.1 z.2) := by certify_cost
    exact .input (.pair (.comp (.fst (.snd .arg)) hb) (.fst .arg)) p
  · apply letKeep
    · certify_cost
    apply letKeep
    · have p : Expr F (fun z : Array ℕ × ℕ => edgeAt z.1 z.2) := by certify_cost
      exact .input (.pair (.snd (.fst (.comp (.fst (.snd (.fst .arg))) hb))) (.snd .arg)) p
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    have mv : Move F (fun z : (((((ℕ × E × Links) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
        (z.1.1.1.1.1.2.1,(z.1.1.2,z.1.2,z.1.1.1.2.1,z.1.1.1.2.2,z.2),z.1.1.1.1.1.2.2)) := by
      certify_cost
    exact .input mv (.frame checkedPairLinks)
  · exact .value .snd

theorem checkedBuild {E : Type} {b : E → Outer.Board} {len twice : E → ℕ}
    (hb : View F b) (hl : View F len) (ht : View F twice) :
    Checked F (fun z => keep z (build (b z) (len z) (twice z))) := by
  have body := checkedLoop (E := E) (S := Links)
    (body := fun i z => addEdge (b z) i) ht (checkedAddEdge hb)
  have a : Scalar F Arc := by certify_cost
  exact .pipe (.extend a hl (.lit a (0,0,0))) (.pipe
    (.extend .index (.comp (.fst .arg) (.fst (.fst hb))) (.lit .index 0))
    (.input .assoc body))

theorem checkedAdjacency : Checked F (fun b => keep b (adjacency b)) := by
  unfold adjacency
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  have h := checkedBuild (F := F) (E := (((Outer.Board × ℕ) × ℕ) × ℕ) × ℕ)
    (b := fun z => z.1.1.1.1) (len := Prod.snd) (twice := fun z => z.1.1.2)
    (by certify_cost) (.snd .arg) (by certify_cost)
  exact .output h (.split (.comp .fst (.comp .fst (.comp .fst .fst))) .arg)

end GMP.Tree
