import GMP.Tree.CheckAdjacency
import GMP.Tree.Complete

/-!
# Linear-time construction of the canonical graphic chart

The program takes the original flat graph and its selected-pair mask.
It returns the same board and one chart table. Its component roots are
the maximum numbered vertices, so the resulting tree and chord data
apply to the canonical completion of the incidence basis.

The proof charges all three scans, the arrays (including unused rows),
and every iteration of the shared depth-first-search loop.
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

def params (b : Outer.Board) : Run Params :=
  Cost.bind (size b.2) fun m =>
  Cost.bind (Cost.mul 2 m) fun twice =>
  Cost.bind (Cost.mul 6 m) fun six =>
  Cost.bind (Cost.mul 3 b.1.1) fun three =>
  Cost.bind (Cost.add six three) fun sum =>
  Cost.bind (Cost.add sum 3) fun len =>
  Cost.bind (Cost.mul 2 b.1.1) fun x =>
  Cost.bind (Cost.mul 4 m) fun y =>
  Cost.bind (Cost.add x y) fun fuel =>
  ret (b.1.1,twice,len,fuel)

def setup (b : Outer.Board) : Run (Outer.Board × Array Row) :=
  Cost.bind (adjacency b) fun q =>
  Cost.bind (params b) fun p =>
  Cost.bind (traverse p.1 p.2.1 p.2.2.1 p.2.2.2 q) fun a =>
  keep b (loop p.2.1 (stamp b a.nodes) a.rows)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprParams : Expr F params := by certify_cost

theorem checkedSetup : Checked F setup := by
  have final : Checked F (fun z : (Outer.Board × ℕ) × Machine =>
      keep z.1.1 (loop z.1.2 (stamp z.1.1 z.2.nodes) z.2.rows)) := by
    have mv : Move F (fun z : (Outer.Board × ℕ) × Machine =>
        (((z.1.1,z.2.nodes),z.1.2),z.2.rows)) := by certify_cost
    exact .input mv checkedFinish
  have mv : Move F (fun z : (Outer.Board × Links) × Params =>
      ((z.1.1,z.2.2.1),z.2,z.1.2)) := by certify_cost
  exact .pipe checkedAdjacency (.bind (.input (.fst .arg) exprParams)
    (.pipe (.input mv (.frame checkedTraverse)) final))

end Syntax

def routine : Routine (ZMod 2) Outer.Board (Outer.Board × Array Row) :=
  ⟨setup,checkedSetup⟩

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}

theorem params_eq (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) :
    params (board G s) = ((n,2*m,capacity n m,2*n+4*m),18) := by
  simp only [params,Cost.bind,Cost.mul,Cost.add,ret,size,board,GMP.size_mask]
  rfl

theorem setup_spec (forest : G.Feasible s) :
    let z := setup (GMP.encode G,GMP.mask s)
    z.1.1 = (GMP.encode G,GMP.mask s) ∧ Nonempty (Chart G s z.1.2) ∧
    z.2 ≤ 52 + 57*n + 224*m := by
  obtain ⟨⟨q,offers,sz,rep⟩,c₁⟩ := adjacency_spec G s
  obtain ⟨⟨w,h⟩,c₂⟩ := traverse_spec forest offers sz rep
  obtain ⟨rows,c₃⟩ := finish_spec h
  change (setup (board G s)).1.1 = board G s ∧ Nonempty (Chart G s (setup (board G s)).1.2)
    ∧ (setup (board G s)).2 ≤ _
  simp only [setup,Cost.bind,params_eq,keep]
  exact ⟨trivial,h.chart rows,by omega⟩

theorem setup_reduced (forest : G.Feasible s) (hm : 0 < m) (hn : n ≤ 4*m) :
    let z := setup (GMP.encode G,GMP.mask s)
    z.1.1 = (GMP.encode G,GMP.mask s) ∧ Nonempty (Chart G s z.1.2) ∧ z.2 ≤ 504*m := by
  obtain ⟨eq,h,cost⟩ := setup_spec forest
  exact ⟨eq,h,by omega⟩

end GMP.Tree
