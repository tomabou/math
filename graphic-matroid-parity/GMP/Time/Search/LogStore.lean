import GMP.Time.Search.Core

/-!
# Updating the reservation counter and the read-back record

The counter is advanced exactly once per pivot, irrespective of
the number of labels arriving simultaneously.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def tick (z : Order × Core) : Run (Order × Core) :=
  Cost.bind (count (z.2.used,z.1.1.bud)) fun i =>
  Cost.bind (Cost.frame Cost.appendCell
    ((z.1,(((z.2.sizes,z.2.base,i),z.2.input),z.2.work,z.2.data)),z.2.log,event z.1.1)) fun s =>
  ret (s.1.1,s.1.2.1,s.1.2.2.1,s.2,s.1.2.2.2)

theorem tick_checked : Checked Bit tick := by
  unfold tick event
  certify_cost [count_checked,append_event]

def post (q : Core) (d : Plan) (a : Registry) : Core :=
  (((q.sizes,q.base,q.used + if d.bud = 0 then 0 else 1),q.input),q.work,q.log.push (event d),a)

theorem tick_spec (r : Order) (q : Core) :
    (tick (r,q)).1 = (r,q.post r.1 q.data) ∧ (tick (r,q)).2 ≤ 9 := by
  obtain ⟨e,t⟩ := count_spec q.used r.1.bud
  simp only [tick,Cost.bind,Cost.frame,ret,e,Cost.appendCell,post,true_and]
  omega

def publish (z : Order × Core) : Run (Order × Core) :=
  Cost.bind (Cost.frame Registry.publish ((z.2.1,z.2.work,z.2.log),z.1,z.2.data)) fun a =>
  tick (a.2.1,a.1.1,a.1.2.1,a.1.2.2,a.2.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [Registry.publish_checked,tick_checked]

theorem publish_eq (r : Order) (q : Core)
    (eq : (Registry.publish (r,q.data)).1.1 = r) :
    let a := Registry.publish (r,q.data)
    (publish (r,q)).1 = (r,q.post r.1 a.1.2) ∧ (publish (r,q)).2 ≤ a.2 + 10 := by
  let a := Registry.publish (r,q.data)
  obtain ⟨e,t⟩ := tick_spec r (q.1,q.work,q.log,a.1.2)
  dsimp only [a] at e t
  simp only [publish,Cost.bind,Cost.frame,eq,e]
  exact ⟨rfl,by omega⟩

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {fn g : Node n m → Physical.Code (Node n m)}
  {a : Registry} {q : Core}

theorem Ready.post (ok : q.Ready G s t fn)
    (act : Action G.matrix s t k x y w d xs live) (new : a.Ready G s w g)
    (trace : Lineage G.matrix s w g) :
    (q.post d a).Ready G s w g := by
  refine ⟨?_,ok.list,ok.workspace,act.view ok.journal,new,trace⟩
  change (q.sizes,q.base,q.used + if d.bud = 0 then 0 else 1) = _
  simp only [sizes,base,used,ok.header,act.used]

end GMP.Search.Change.Core
