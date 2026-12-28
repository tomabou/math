import GMP.Cluster.Mesh.Bridge
import GMP.Cluster.Inorder.Build

/-!
# Constructing the cluster store from a DFS chart

The chart is preserved. All temporary tables other than the final
mesh, cluster records, inverse leaf map and sparse index are discarded.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Reduction.ArrayCode

def assemble (a : Mesh) (t : Order.Output) (r : RMQ) : Store :=
  (a,t.1.2,t.2.1,t.2.2,r)

def pipeline (expand : Input → Run Rake.Output) (order : Rake.Output → Run Order.Output)
    (mesh : Mesh.Source → Run Mesh) (index : Inorder.Source → Run RMQ) (x : Input) :=
  Cost.bind (expand x) fun d =>
  Cost.bind (order d) fun t =>
  Cost.bind (mesh (x.2,d.1,t)) fun a =>
  Cost.bind (index (x.1,t)) fun r =>
  ret (assemble a t r)

def setup := pipeline Rake.build Order.setup Mesh.setup Inorder.build

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedPipeline {expand : Input → Run Rake.Output}
    {order : Rake.Output → Run Order.Output} {mesh : Mesh.Source → Run Mesh}
    {index : Inorder.Source → Run RMQ}
    (exp : Checked F (fun x => keep x (expand x)))
    (ord : Checked F (fun x => keep x (order x)))
    (mt : Checked F (fun x => keep x (mesh x)))
    (idx : Checked F (fun x => keep x (index x))) :
    Checked F (fun x => keep x (pipeline expand order mesh index x)) := by
  have mv : Move F (fun z : Input × Rake.Output × Order.Output =>
      (z.1.1,z.1.2,z.2.1.1,z.2.2)) := by certify_cost
  have choose : Move F (fun z : ℕ × Mesh.Source × Mesh =>
      ((z.2.1.1,z.2.2),z.1,z.2.1.2.2)) := by certify_cost
  have out : Move F (fun z : (Array Tree.Row × Mesh) × Inorder.Source × RMQ =>
      ((z.2.1.1,z.1.1),assemble z.1.2 z.2.1.2 z.2.2)) := by unfold assemble; certify_cost
  exact .pipe exp (.pipe (.frame ord) (.pipe (.input mv (.frame mt))
    (.pipe (.input choose (.frame idx)) (.value out))))

theorem checkedSetup : Checked F (fun x => keep x (setup x)) :=
  checkedPipeline Rake.checkedBuild Order.checkedSetup Mesh.checkedSetup Inorder.checkedBuild

end Syntax

variable {n : ℕ} {rows : Array Tree.Row} {high : ℕ → ℕ} {p : Rake.Journal}
  {d : Rake.Output} {a : Mesh} {t : Order.Output} {r : RMQ}

theorem node_count (n : ℕ) : Rake.limit (2*n+1) = 4*n+1 := by
  unfold Rake.limit
  omega

theorem Mesh.Bridge.layout (h : Mesh.Bridge n rows high p d t (assemble a t r)) :
    Layout (assemble a t r) (2*n+1) (4*n+1) (Rake.rounds n) := by
  rw [← node_count]
  exact Mesh.layout h.realized h.order.tree h.order.size h.order.inverse

theorem Mesh.Bridge.permutation (h : Mesh.Bridge n rows high p d t (assemble a t r)) :
    Order.Permutes (4*n+1) (Inorder.key t.2.1) := Inorder.order h.layout

theorem Mesh.Bridge.prepared (h : Mesh.Bridge n rows high p d t (assemble a t r))
    (idx : RMQ.Index (4*n+1) (Inorder.key t.2.1) (RMQ.score t.2.1) r) :
    Prepared n rows (assemble a t r) (Rake.rounds n) := by
  have v : Valid (2*n+1) 1 := ⟨le_rfl,by omega⟩
  refine ⟨h.realized.graph,h.layout,Inorder.answer h.layout idx,
    ?_,fun _ hi => Mesh.point _ hi,fun _ hi _ hj => h.unused hi hj,
    fun _ yes => h.selected yes,fun _ yes _ hi _ hj => h.position yes hi hj⟩
  rw [h.dummy]
  exact h.realized.perm.maps _ v

end GMP.Cluster
