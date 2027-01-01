import FastLDMI.Audit.MutableLease.Clear
import FastLDMI.Audit.MutableLease.Batch
import FastLDMI.Blocking.Pipe.Tier.LitePrepare

/-! # Exact transfer from the installed shared handle to a parsed duel

The mask loop is run once at setup. Each use in this entire stream has
only one reference load for the shared mask. It is the fifth full
table construction that stores the auxiliary label. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Blocking.Route Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
open Blocking.Tree BandInput BandInput.Swift Tokens

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
local notation "Row" => Index d
local notation "Key" => BandInput.Swift.Label d
variable {w : Zone (Index d) (BandInput.Swift.Label d) K}
    {ψ : (Index d) → (Index d)} {s : Sides (Index d)} {v : CacheBook (Index d) (BandInput.Swift.Label d) K}
    {st st' : List (Stroke (Index d) (BandInput.Swift.Label d) K)} {rs rs' : List (Blocking.Route.Pipe.Reply (Index d) K)}
    {q : MM.Result (CacheBook (Index d) (BandInput.Swift.Label d) K × Blocking.Route.Pipe.Reply (Index d) K)}

set_option maxRecDepth 2700
set_option synthInstance.maxSize 2100
set_option maxHeartbeats 250000

/-- The result and clock of any parsed duel at these dimensions can use
the actual shared handle in the installation. The equality splits the
two original clocks into the mask loop, the rest of the installation,
the rest of the duel and the primitive events for the edits. -/
theorem incoming (z : BandInput d V W D K) (y : Prepared d D K)
    (h : Duel w ψ st rs v s st' rs' q) :
    let t := installation z y
    let o := numericOrder d.capacity
    let b := runMicro (clearCode K o.axis) ()
    let a := otherSetup o (numericOrder_dense _) z.raw z.sources y.live y.color
      d.side d.levels (Fuel.store d.capacity) true
    b.Emits t.value.clear (4 + 5*o.axis.len) ∧ t.cost = b.events.length + a ∧
    ∃! u : DuelLog Row Key K, u.valid ∧ st = u.strokes ++ st' ∧ rs = u.answers ++ rs' ∧
      FromHandle w t.value.clear (observe w ψ u v s) q ∧
      t.cost + q.cost = b.events.length + a + (observe w ψ u v s).rest +
        spentWith w t.value.clear (observe w ψ u v s).edits := by
  have g := charged (numericOrder d.capacity) (numericOrder_dense _) z.raw z.sources
    y.live y.color d.side d.levels (Fuel.store d.capacity) true
  obtain ⟨u,⟨a,b,c,e,_⟩,_⟩ := parsed w h
  have p := handle w (installation z y).value.clear g.2.1 _ _ e
  refine ⟨g.1,g.2.2,u,⟨a,b,c,p,?_⟩,?_⟩
  · rw [Nat.add_assoc _ (observe w ψ u v s).rest,p.exactTime]
    exact congrArg (· + q.cost) g.2.2
  rintro j ⟨f,l,m,_⟩
  exact (DuelLog.parse f a (l.symm.trans b) (m.symm.trans c)).1

/-- For a whole sequence the all-false array is still built just once. -/
theorem scan (z : BandInput d V W D K) (y : Prepared d D K)
    {m : PhysicalState Row Key K} {x : MM.Result (List (Reply Row K))}
    (h : Tokens.Scan w st rs m x) :
    let t := installation z y
    let o := numericOrder d.capacity
    let b := runMicro (clearCode K o.axis) ()
    let a := otherSetup o (numericOrder_dense _) z.raw z.sources y.live y.color
      d.side d.levels (Fuel.store d.capacity) true
    b.Emits t.value.clear (4 + 5*o.axis.len) ∧ t.cost = b.events.length + a ∧
    ∃ (ps : List (PacketLog Row Key K)) (unused : List (Reply Row K)),
      (∀ p ∈ ps, p.valid) ∧ st = ps.flatMap PacketLog.strokes ∧
      rs = ps.flatMap PacketLog.answers ++ unused ∧
      FromHandle w t.value.clear (process w ps m) x ∧
      t.cost + x.cost = b.events.length + a + (process w ps m).rest +
        spentWith w t.value.clear (process w ps m).edits := by
  have g := charged (numericOrder d.capacity) (numericOrder_dense _) z.raw z.sources
    y.live y.color d.side d.levels (Fuel.store d.capacity) true
  obtain ⟨u,t,a,b,c,p⟩ := from_handle w h (installation z y).value.clear g.2.1
  refine ⟨g.1,g.2.2,u,t,a,b,c,p,?_⟩
  rw [Nat.add_assoc _ (process w u m).rest,p.exactTime]
  exact congrArg (· + x.cost) g.2.2

end
end FastLDMI.Audit.MutableLease
