import NR53.ClassWrite
import NR53.SparseRead

/-! The numerical nonzero stream is indexed by row classes and column slots. The correctness hypotheses do not impose an ordering on the sparse supports. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

open Beta TreeBasis

structure Model (F : Type) [Field F] where
  p : Partition
  C : Type
  [dc : DecidableEq C]
  c : C → ℕ
  ic : Function.Injective c
  cols : List C
  cover : ∀ x, x ∈ cols
  unique : cols.Nodup
  M : p.P → C → F
  same : ∀ u, M (p.rep (p.label u)) = M u
  b : p.Q → Unit → F
  active : p.Q → Bool
  live : ∀ q, active q = true ↔ Beta.Live b q
  marks : Mem Bool
  read : ∀ q, marks (p.tag q) = active q
  l : List (p.Q × C)
  nd : l.Nodup
  iff : ∀ q v, (q,v) ∈ l ↔ M (p.rep q) v ≠ 0
attribute [instance] Model.dc

namespace Model
variable (w : Model F)

def data : Entries F :=
  ⟨w.p.Q,w.C,Unit,w.p.tag,w.c,w.p.inj.comp w.p.groups.exactKey.injective,
    w.ic,w.M ∘ w.p.rep,w.b,w.active,w.live,w.l,w.nd,w.iff⟩

def layer : Layer F :=
  ⟨w.p.P,w.p.Q,w.C,Unit,w.p.groups,w.p.addr,w.c,w.p.inj,w.ic,
    w.p.ps,fun i _ => w.p.full i,w.cols,w.cover,w.p.ids,w.active,w.b,w.live,
    fun q _ => w.p.all q,w.M,w.same,w.data.D,w.data.row,w.data.columns,
    fun q => (w.data.rows q).1,fun q => (w.data.rows q).2⟩

omit [DecidableEq F] in
theorem cost : Step.charge w.layer ≤ w.cols.length + 2*w.l.length + 2*w.p.ps.length := by
  have a := w.data.costs (rows := w.p.ids) (cols := w.cols) w.p.distinct w.unique
  change nnz w.p.ids w.data.row ≤ w.l.length ∧ nnz w.cols w.data.D ≤ w.l.length at a
  change w.cols.length + nnz w.cols w.data.D + w.p.ids.length + nnz w.p.ids w.data.row +
    w.p.ps.length ≤ _
  have h := w.p.size
  omega
end Model

end NR53.Transfer
