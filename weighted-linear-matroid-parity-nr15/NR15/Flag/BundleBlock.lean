import NR15.Flag.BundleCharge
import NR15.Flag.BundleBelongs
import NR15.Flag.BundleShown
import NR15.Flag.TagRecords
import NR15.Flag.OrderedRatedCalendar

/-! The return value of a solver call. Evaluation plans and tags are
ordinary memory objects. No evaluations need to be materialized now. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}


abbrev Plans (F : Type) := Script.Act F × Script.Act F
abbrev Block (F : Type) := Packet × Plans F × TagTree.Array
def active (x : Block F) (u : Bool) := if u then x.2.1.2 else x.2.1.1

abbrev Input (F : Type) := Job F × Mem ℕ × TagTree.Array
def batch (x : Input F) :=
  TF.proofs (wires x.1) x.1.2.1 x.2.1 x.2.2
def emit (x : Input F) : Block F :=
  (issued x.1,(stage x.1 false,stage x.1 true),TagTree.add (batch x))

theorem replay (x : Input F) (u : Bool) : active (emit x) u = stage x.1 u := by
  cases u <;> rfl

structure Resides (d : Ledger F N L) (x : Packet) (tag : L → ℕ)
    (A : TagTree.Array) (n k : ℕ) : Prop extends Stores d x where
  bound : ∀ i : Fin d.n, name x i.val < n
  trace : ∀ i, TagTree.Valid A n (token x i.val) ((d.marks i).image tag) (2 + k)

variable {x : Packet} {tag : L → ℕ} {A B : TagTree.Array}

theorem Resides.grow (h : Resides d x tag A n k) (a : TagTree.Agrees A B n)
    (b : n ≤ m) (c : k ≤ j) : Resides d x tag B m j := by
  refine ⟨h.toStores,fun i => (h.bound i).trans_le b,fun i => ?_⟩
  exact (h.trace i).grow a b (Nat.add_le_add_left c 2)

end NR15.Flag.Ordered.Bundle

