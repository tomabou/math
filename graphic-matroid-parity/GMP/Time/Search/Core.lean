import GMP.Time.Search.Journal
import GMP.Time.Search.Revisions

/-!
# The numerical state of a running search

State projection only occurs on the proof side. Credits for future
mutations are released by the actual increase in the number of
distinct labels, including labels of retired vertices.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Info := (ℕ × ℕ) × ℕ × ℕ
abbrev Core := (Info × Array ℕ) × Workspace × Journal × Registry

namespace Core

abbrev info (q : Core) := q.1.1
abbrev sizes (q : Core) := q.info.1
abbrev base (q : Core) := q.info.2.1
abbrev used (q : Core) := q.info.2.2
abbrev input (q : Core) := q.1.2
abbrev work (q : Core) := q.2.1
abbrev log (q : Core) := q.2.2.1
abbrev data (q : Core) := q.2.2.2
abbrev guide (q : Core) := q.data.guide
abbrev stamps (q : Core) := q.data.slots.1

def start (z : (ℕ × ℕ) × Array ℕ × Registry) : Run Core :=
  Cost.bind (Cost.mul 2 z.1.2) fun tmp =>
  Cost.bind (Cost.add tmp z.1.1) fun base =>
  Cost.bind (Cost.size z.2.2.rows) fun N =>
  Cost.bind (Cost.frame Workspace.reserve ((((z.1,base,0),z.2.1),z.2.2),N)) fun a =>
  Cost.bind (Cost.extend a 0 ((false,0,0,0,0) : Event)) fun b =>
  ret (b.1.1.1,b.1.2,b.2,b.1.1.2)

theorem start_checked : Checked Bit start := by certify_cost [Workspace.reserve_checked]

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)}
  {a : Registry} {r : Array ℕ} {q : Core}

def view (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (q : Core) :=
  Journal.view G.matrix s q.log

def credit (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (q : Core) :=
  q.data.group.charge + 912 * (Tree.capacity n m - (Routes.labels (view G s q)).card)

structure Ready (q : Core) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (fn : Node n m → Physical.Code (Node n m)) : Prop where
  header : q.info = ((n,m),2*m+n,t.used)
  list : q.input.toList = (config G.matrix s).input.map num
  workspace : q.work.Ready (Tree.capacity n m)
  journal : q.view G s = t
  directory : q.data.Ready G s t fn
  lineage : Lineage G.matrix s t fn

theorem start_spec (ok : a.Ready G s (initial G.matrix s) Physical.unit)
    (list : r.toList = (config G.matrix s).input.map num) :
    let N := Tree.capacity n m
    let z := start ((n,m),r,a)
    z.1.data = a ∧ z.1.Ready G s (initial G.matrix s) Physical.unit ∧
      z.2 + z.1.credit G s ≤ 20 + 924*N + a.group.charge := by
  obtain ⟨T⟩ := ok.chart
  simp only [start,Cost.bind,Cost.frame,Cost.mul,Cost.add,Cost.size,T.size,Cost.extend,
    Cost.alloc,Array.replicate_zero,Workspace.reserve_cost,ret,data]
  refine ⟨trivial,⟨rfl,list,Workspace.reserve_ready _,rfl,ok,.start⟩,?_⟩
  simp only [credit,data]
  omega

end Core
end GMP.Search.Change
