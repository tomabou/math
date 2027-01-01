import FastLDMI.Audit.PrivateBatch.Respond
import FastLDMI.Audit.PrivateBatch.Trial
import FastLDMI.Execution.Subcall.Mounted

/-! # A staged batch with privately copied scratch

The same controls computed by `stamp` feed both the search plan and
the chosen implementation of the physical pivot. No proof of a clock
bound or admissible result is an input of the following code.
-/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic CellOrigin
noncomputable section

set_option maxHeartbeats 500000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {I K : Type} {m i n N u b : ℕ} [Field K] [DecidableEq K]
  {data : Label m i}

open Concrete Tier.Emit


def queries [DecidableEq I] (w : Worker (Fin n) I K)
    (c : Marked.Controller (Fin n) I K) (r : Cache.Rig (Fin n) I K m)
    (find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I))
    (α : I → ℤ) : Search (Request (Fin n) I K) (Packet (Fin n) I K)
      (Cache.Rig.Request (Fin n) I K) (Cache.Rig.Exposed (Fin n) I K) (Marked.Answer (Fin n) I) :=
  ⟨Marked.ask,⟨r.prepare,find⟩,answer w c α⟩

theorem queries_correct [DecidableEq I] (w : Worker (Fin n) I K)
    (c : Marked.Controller (Fin n) I K) (r : Cache.Rig (Fin n) I K m)
    (find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I))
    (α : I → ℤ) (ok : Sound c.positive w) :
    Aligned (discount c.positive w) (queries w c r find α).run
      (Subcalls.Upper.search c r find α).run :=
  Search.compatible (Subcalls.Upper.search c r find α) (answer w c α)
    (discount c.positive w) (answer_correct ok α)

abbrev Offers (m i : ℕ) (K : Type) := Request (Term m i) (Fin i) K
abbrev Bundle (m i : ℕ) (K : Type) := Packet (Term m i) (Fin i) K
abbrev Batch (m i : ℕ) (K : Type) :=
  Program (Offers m i K) (Bundle m i K) (Bundle m i K)

variable (g : Hardware) (v : g.Valid) (h : Geometry m i N u data) (s : Finder.Tied.Source K)
    (α : Fin i → ℤ)

def worker (R : ℕ) : Worker (Term m i) (Fin i) K :=
  fun j => Isolated.pivot g.kernels (both m i) data.M R h.size.pos
    j.source j.table j.oldMat j.live j.before j.newMat j.terminals j.pairs j.after

def handler (R : ℕ) : Marked.Handler (Term m i) (Fin i) K :=
  Summit.handler g.kernels (both m i) data.M R h.size.pos

theorem worker_sound (R : ℕ) : Sound (handler (K:=K) g h R) (worker g h R) :=
  fun _ => Isolated.pivot_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Isolated.dimension m i h.room)

def mounted (x : Spiral.Controls b N m i data.M) : Batch m i K :=
  let r := Spiral.resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let c := strip (Marked.control g.kernels (handler g h x.maxDepth) (r.side (Platter.procedure find)))
  trials (queries (worker g h x.maxDepth) c r find α).run data

def margin (R : ℕ) : Offers m i K → ℕ :=
  discount (handler g h R) (worker g h R)

theorem mounted_correct (x : Spiral.Controls b N m i data.M) :
    Aligned (margin g h x.maxDepth) (mounted g v h s α x)
      ((Subcalls.dispatch g v h s x).batch α).code.run := by
  let r := Spiral.resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let c := strip (Marked.control g.kernels (handler g h x.maxDepth) (r.side (Platter.procedure find)))
  exact (queries_correct (worker g h x.maxDepth) c r find α (worker_sound g h x.maxDepth)).repeated data

def batch : Batch m i K :=
  staged (Spiral.stamp g.threshold N m i data.M) (mounted g v h s α)

theorem batch_correct :
    Aligned (margin g h (largeLimit N)) (batch g v h s α)
      ((Subcalls.device g v h s).batch α).code.run := by
  let p := Spiral.stamp g.threshold N m i data.M
  have e : p.val.maxDepth = largeLimit N := by
    unfold p
    rw [Spiral.stamp_val]
    rfl
  rw [← e]
  exact stage p (mounted g v h s α) (mounted_correct g v h s α p.val)


end
end FastLDMI.Audit.PrivateBatch
