import GMP.Cluster.Mesh.Layout

/-!
# Materializing the three mesh tables

The first table maps input labels to leaf ranks. The second stores
the subtree interval of each rank. The third stores all incident
ranks in fixed-width rows.
-/

namespace GMP.Cluster.Mesh

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Cluster.Order

abbrev Source := Array Tree.Row × Comb.Data × Order.Output
abbrev Sizes := ℕ × ℕ × ℕ

def name (s : Source) (i : ℕ) :=
  branch (Cost.eq i 0) (fun _ => readRank s.2.2.2.1 1) fun _ =>
  Cost.bind (Cost.read s.1 i Tree.blank) fun t =>
  branch (ret t.1) (fun _ =>
    Cost.bind (Comb.branchName t.2.1) fun u =>
    readRank s.2.2.2.1 u) (fun _ => ret 0)

def side (s : Source) (r : ℕ) : Run Interval :=
  branch (Cost.eq r 0) (fun _ => ret (0,0)) fun _ =>
  Cost.bind (Cost.read s.2.2.2.2 r 0) fun slot =>
  Cost.bind (Cost.add slot 1) fun x =>
  Cost.bind (Comb.readCell s.2.1 x) fun u =>
  ret (x,u.past)

def triple (x : ℕ) (u : Cell) : Run Ports :=
  branch (Cost.eq x 1) (fun _ => ret (1,0,0)) fun _ =>
  Cost.bind (Cost.sub x 1) fun a =>
  Cost.bind (Cost.sub u.left 1) fun b =>
  Cost.bind (Cost.sub u.right 1) fun c =>
  ret (a,b,c)

def edges (s : Source) (x : ℕ) : Run Ports :=
  Cost.bind (Comb.readCell s.2.1 x) fun u =>
  Cost.bind (triple x u) fun t =>
  Cost.bind (readRank s.2.2.2.1 t.1) fun a =>
  Cost.bind (readRank s.2.2.2.1 t.2.1) fun b =>
  Cost.bind (readRank s.2.2.2.1 t.2.2) fun c =>
  ret (a,b,c)

def lengths (s : Source) : Run Sizes :=
  Cost.bind (size s.1) fun count =>
  Cost.bind (Cost.add count 1) fun n =>
  Cost.bind (Cost.add s.2.2.1.1 1) fun a =>
  Cost.bind (Cost.add a 1) fun b =>
  ret (n,a,b)

def setup (s : Source) : Run Mesh :=
  Cost.bind (lengths s) fun cap =>
  Cost.bind (fill 0 cap.1 (name s)) fun names =>
  Cost.bind (fill (0,0) cap.2.1 (side s)) fun cuts =>
  Cost.bind (fill (0,0,0) cap.2.2 (edges s)) fun inc =>
  ret (names,cuts,inc)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsName : Reads F name := by unfold Reads; certify_cost

theorem readsSide : Reads F side := by
  unfold Reads side
  apply Expr.branch
  · certify_cost
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · exact .input (.pair (.fst (.snd (.fst (.fst (.fst .arg))))) (.snd .arg)) Comb.readsCell
  certify_cost

theorem readsEdges : Reads F edges := by
  unfold Reads edges
  apply letExpr
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) Comb.readsCell
  certify_cost

theorem checkedSetup : Checked F (fun s => keep s (setup s)) := by
  have first := checkedFill (n := fun z : Source × Sizes => z.2.1) (d := fun _ => 0)
    (by certify_cost) (by certify_cost) ((readsName (F := F)).focus (.fst .arg))
  have second := checkedFill (n := fun z : (Source × Sizes) × Array ℕ => z.1.2.2.1)
    (d := fun _ => (0,0)) (by certify_cost) (by certify_cost)
    ((readsSide (F := F)).focus (.fst (.fst .arg)))
  have third := checkedFill
    (n := fun z : ((Source × Sizes) × Array ℕ) × Array Interval => z.1.1.2.2.2)
    (d := fun _ => (0,0,0)) (by certify_cost) (by certify_cost)
    ((readsEdges (F := F)).focus (.fst (.fst (.fst .arg))))
  have out : Move F (fun z : (((Source × Sizes) × Array ℕ) × Array Interval) × Array Ports =>
      (z.1.1.1.1,z.1.1.2,z.1.2,z.2)) := by certify_cost
  unfold setup
  apply letKeep
  · certify_cost
  exact .pipe first (.pipe second (.pipe third (.value out)))

end Syntax
end GMP.Cluster.Mesh
