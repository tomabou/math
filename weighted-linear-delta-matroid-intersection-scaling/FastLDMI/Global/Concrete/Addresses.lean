import FastLDMI.Global.Spiral.Root
import FastLDMI.TS2.Program.Forest
import FastLDMI.TS2.Stitch.Shape

/-! # Index arithmetic for the two ambient layouts -/

namespace FastLDMI.Global.Concrete.Addresses
open Global.Spiral TS2
noncomputable section
variable {A V : Type} [Fintype V]


/-- The ordinary mode and the weighted mode share the same three
contiguous ranges. The ordinary mode already has the serialization as
its compact-store shape. -/
theorem same_order (m : ℕ) :
    (TS2.Program.supplied (TS2.Stitch.serialize m)).pos =
      pointOrder (Global.rows m) m := by
  ext x
  rfl

/-- Read an array at the physical single-word key. The expression on
the right is the address view of the same array. -/
theorem read (v : Ambient.Layout V) (x : V → A) (i : V) :
    Pulse.read x i = Pulse.read (x ∘ v.pos.symm) (v.pos i) := by
  simp [Pulse.read]

/-- Membership is a single read into the already constructed bit page. -/
theorem bit [DecidableEq V] (v : Ambient.Layout V)
    (s : Finset (Fin (Fintype.card V))) (i : V) :
    Pulse.bit (v.bits s) i = Pulse.bit s (v.pos i) := by
  simp [Pulse.bit,Ambient.bit_at]

/-- Once keys are represented at physical addresses, the inner loop
can pass its own index. Two local references and their sequencing
have precisely the cost of the declared address access. -/
theorem loop (v : Ambient.Layout V) (p : V → Pulse A)
    (j : Fin (Fintype.card V)) :
    Ambient.loop v p j =
      (Pulse.link (Pulse.link (Pulse.ref j) Pulse.ref) (p ∘ v.pos.symm)) := by
  rfl

/-- The physical enumeration is the existing ordinal table in both modes. -/
theorem weighted_lookup (m i : ℕ) (k : Fin (Fintype.card (Point m i))) :
    (both m i).indices[k.val]? = some ((pointOrder m i).symm k) :=
  pointOrder_inverse k

theorem ordinary_lookup (m : ℕ) (k : Fin (Fintype.card (Recursive.Space m))) :
    (Stitch.axis m).indices[k.val]? =
      some ((TS2.Program.supplied (Stitch.serialize m)).pos.symm k) := by
  rw [same_order]
  exact pointOrder_inverse k

end
end FastLDMI.Global.Concrete.Addresses
