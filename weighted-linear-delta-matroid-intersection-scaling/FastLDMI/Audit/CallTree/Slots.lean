import FastLDMI.Audit.CallTree.Permitted

/-! # Exact count of potential service entries from child logs -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


def slots (l : List (Leaf C E)) := (l.map Leaf.slot).sum

omit [Field K] in
theorem slots_append (a b : List (Leaf C E)) : slots (a ++ b) = slots a + slots b := by
  simp [slots]

omit [Field K] in
theorem slots_engine (C : StorageOps m i K X) (l : Log E) :
    slots (l.map (Leaf.engine (C:=C))) = (commands l).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons]
    change (Leaf.engine (C:=C) e).slot + slots (l.map _) = _
    rw [ih]
    cases e <;> simp [Leaf.slot,commands,commandPart,Nat.add_comm]

omit [Field K] in
theorem slots_expr (C : StorageOps m i K X) (E : ChartEngine m i K X)
    (u : List Steps.Event) :
    slots ((u.map Creation.build).map (Leaf.entry (C:=C) (E:=E))) = 0 := by
  induction u with
  | nil => rfl
  | cons e l ih =>
    change 0 + slots ((l.map Creation.build).map (Leaf.entry (C:=C) (E:=E))) = _
    rw [ih]

def Source.release : Source m i K X → ℕ
  | .first _ => 0
  | .next _ => 1

variable {s : Source m i K X}

theorem slots_entry (E : ChartEngine m i K X) (a : Material C h s) :
    slots (a.log.map (Leaf.entry (E:=E))) = s.release := by
  simp only [Material.log,List.map_append,slots_append,slots_expr]
  have u : slots (a.before.map (Leaf.entry (E:=E))) = s.release := by
    cases a <;> rfl
  rw [u]
  rfl

theorem Child.slots_eq (d : Child C E h s) :
    slots d.log = s.release + (commands d.numerical).length := by
  simp only [Child.log,slots_append,slots_entry,slots_engine,Child.final_ops]
  rfl

end FastLDMI.CallTree
