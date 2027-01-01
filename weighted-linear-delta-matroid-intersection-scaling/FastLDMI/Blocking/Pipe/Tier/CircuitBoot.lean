import FastLDMI.Blocking.Pipe.Tier.CircuitBootStored

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}


variable [Fintype I] [Fintype X] {w : Zone I X K}
    {α : Panel I} {q : Room w.plan.slot} {p : Pad I} {R : Frame I}

/-- Start a replay at the supplied panel. The registry and all table
handles refer to the parallel arrays written by the two passes. -/
def boot (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I) :
    Result (Stage q I K) :=
  let z := Boot.arrays w
  let r := Registry.create q (Boot.keys z.value) (Boot.listed z.value)
  ⟨⟨⟨α.pad,r.value,Boot.used z.value,Boot.rows z.value,Boot.marks z.value⟩,α.refs⟩,
   callWith 1+z.cost+fields 5+callWith 3+r.cost+fields 2+formNode 5+formNode 2+produce 1⟩

theorem boot_credit (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I) :
    (boot w q α).value.table.names.credit = 0 :=
  (Registry.create_ok q (Boot.keys (Boot.arrays w).value)
    (Boot.listed (Boot.arrays w).value)).2.2.1

theorem boot_posted (q : Room w.plan.slot) (t : StrictAnti w.plan.ord) :
    (boot w q α).value.table.names.posted = w.publicNames :=
  (Registry.create_ok q (Boot.keys (Boot.arrays w).value)
    (Boot.listed (Boot.arrays w).value)).2.1.trans (Boot.listed_eq t.injective)

theorem boot_cost (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I) :
    (boot w q α).cost ≤ 10^6*(1+w.dia.len+w.dex.len) := by
  have z := Boot.arrays_cost w
  have r := (Registry.create_ok q (Boot.keys (Boot.arrays w).value)
      (Boot.listed (Boot.arrays w).value)).2.2.2
  simp only [boot,Zone.dex] at z ⊢
  scalar_charges

theorem boot_ok (q : Room w.plan.slot) (ok : α.Ok w.matrix w.sources L w.plan.base)
    (v : Prefix w.matrix w.sources L w.live)
    (u : Palette w.matrix w.sources w.live w.plan.base) (t : StrictAnti w.plan.ord) :
    (boot w q α).value.view = α ∧
      Live (boot w q α).value w.matrix w.sources L w.live w.plan.base (initialState w) ∧
      (boot w q α).cost ≤ 10^6*(1+w.dia.len+w.dex.len) := by
  have g := Boot.admissible v α
  have e := Registry.create_ok q (Boot.keys (Boot.arrays w).value)
      (Boot.listed (Boot.arrays w).value)
  exact ⟨rfl,⟨ok,⟨e.1.trans (Boot.keys_eq t.injective),Boot.used_eq t.injective,
    Boot.rows_eq t.injective,Boot.mark_ok t.injective u rfl g⟩,u,g⟩,boot_cost ..⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
