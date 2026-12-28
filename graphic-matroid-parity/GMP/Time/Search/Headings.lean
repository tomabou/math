import GMP.Time.Search.Origin

/-!
# What the arrival register must record

Every old label retains its source and level. Every arriving label
inherits the source of the first endpoint of the current operation.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}

theorem discovery_head (ok : valid A s t) (h : Physical.Discovery (config A s) t k x y)
    (both : Bool) (hz : z ∈ Roll.Lower.labels (config A s) t x y both) :
    (((config A s).discover t k x y both).path z).head? = (t.path x).head? := by
  obtain ⟨_,slot⟩ := h.slot
  have non := ok.2.2.1.paths x (h.core.ord.slots _ _ _ slot).1
  let c := config A s
  let d := c.make t x y (c.pair y)
  cases both
  · have eq : z = c.mate y := List.mem_singleton.mp hz
    change (if z = c.mate y then t.path x ++ [y,c.mate y] else _).head? = _
    rw [ite_eq_left eq,first_append non]
  have new : z = c.mate y ∨ z = y ∨ z = d.tip := by
    change z ∈ [c.mate y,y,d.tip] at hz
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hz
  change (if z = c.mate y then t.path x ++ [d.bud,d.tip] ++ [y,c.mate y]
    else if z = y ∧ (some d.tip).isSome then t.path x ++ [d.bud,d.tip] ++ [c.mate y,y]
    else (c.prepare t x y).liftPath d z).head? = _
  split
  · exact first_twice non _ _
  · next ne =>
    split
    · exact first_twice non _ _
    · next ny =>
      have eq := (new.resolve_left ne).resolve_left (fun e => ny ⟨e,rfl⟩)
      rw [State.liftPath,ite_eq_left eq]
      exact first_append non _

namespace Action

variable (a : Action A s t k x y w d xs live)
include a

theorem selected : t.labeled x = true := by
  cases a with
  | discover h =>
    obtain ⟨_,slot⟩ := h.slot
    exact (h.core.ord.slots _ _ _ slot).1
  | reuse scan => exact (scan.contacts (bank A s)).1
  | insert scan => exact (scan.contacts (bank A s)).1

theorem enters (ok : valid A s t) (hz : z ∈ xs) :
    (w.path z).head? = (t.path x).head? := by
  cases a with
  | discover h both => exact discovery_head ok h both hz
  | reuse scan => exact reuse_head (bank A s) scan hz
  | insert scan found arm => exact insert_head (bank A s) scan found arm hz

theorem prior (ok : valid A s t) (hz : t.labeled z = true) :
    (w.path z).head? = (t.path z).head? ∧
      (config A s).height w z = (config A s).height t z := by
  cases a with
  | discover h both =>
    have e := Routes.grows_unchanged h
      ((bank A s).beforeChart.table _ ⟨ready ok,ok.2.2.1.tracked.table⟩) both hz
    exact ⟨congrArg List.head? e,congrArg (Path.level (config A s).real) e⟩
  | reuse =>
    simp only [Config.height,Config.reuse,State.join,State.install,ite_eq_right (State.old_batch hz),
      and_self]
  | @insert f g scan found arm =>
    let c := config A s
    let d := c.step t f g
    let v := t.pivot d
    have h : v.labeled z = true := by simp [v,State.pivot,hz]
    have same : (c.insertArm t k x y f d).path z = v.path z :=
      (State.install_old (s := v) (c := c) (paths := v.armsPath f x y)
        (ret := some (d.g,d.bud)) (State.old_batch (f := f) h)).1
    exact ⟨(congrArg List.head? same).trans (first_splice ok.2.2.1 arm.splice hz),
      (congrArg (Path.level c.real) same).trans (arm.splice.stable _ hz)⟩

theorem used : w.used = t.used + (if d.bud = 0 then 0 else 1) := by
  cases a with
  | discover h both =>
    cases both
    · rfl
    · let b := ((config A s).make t x y ((config A s).pair y)).bud
      have nz : (lowerPlan A s t k x y true).bud ≠ 0 := ne_of_gt (Names.positive b)
      rw [ite_eq_right nz]
      rfl
  | reuse => rfl
  | @insert f g =>
    have nz : (insertPlan A s t k x y f g).bud ≠ 0 :=
      ne_of_gt (Names.positive ((config A s).step t f g).bud)
    rw [ite_eq_right nz]
    rfl

end Action

end GMP.Search.Change
