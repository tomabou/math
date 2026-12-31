import Rank2.UniformForest.Grouping
import Rank2.Forest.BudgetFreeze

/-! The old and new roots need not coincide even when the underlying
set survives unchanged. Keep both the BFS ticket (canonical first
vertex) and the original root (where the retained tree is anchored).
The resulting row indices are certified against Draft.contract. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}


structure Events (m : ℕ) where
  live : Vector Bool m
  ticket : Vector (Ticket m) m
  advice : Vector (Advice m) m
  blocked : Vector Bool m
  ok : Vector Bool m
  pin : Vector (Fin 2) m

namespace Events

structure Observed (e : Events m) (z : P.Report) (a : Fin m → Fin 2) : Prop where
  live : ∀ v, e.live.get v = P.D v
  ticket : ∀ v, e.ticket.get v = P.snapshot.names v
  advice : ∀ r : P.Nodes, e.advice.get r.val = P.snapshot.index r
  blocked : ∀ i, e.blocked.get (atRoot Y i) = J.frozen i
  ok : ∀ r : P.Nodes, e.ok.get r.val = Draft.ok z r
  pin : ∀ v, e.pin.get v = a v

def blockedAt (e : Events m) (old : Option (Fin m)) : Bool :=
  match old with
  | none => false
  | some t => e.blocked.get t

def row (e : Events m) (d : Sheet m) (v : Fin m) : Header m :=
  let prev := d.read v
  let item := e.ticket.get v
  let ad := e.advice.get item.root
  let live := e.live.get v
  let pin := e.pin.get v
  { owner := if live then if ad.keep then prev.owner else some item.root else none
    parent := if live then if ad.keep then prev.parent else item.parent else v
    frozen := if prev.frozen then true else e.blockedAt prev.owner
    selected := e.ok.get item.root && (!ad.locked.1 && !ad.outer.1)
    pivot := (v,if pin = 0 then 1 else 0) }

variable {e : Events m}

theorem frozen (hu : Describes d Y) (he : e.Observed z a) (v : Fin m) :
    (e.row d v).frozen = (Draft.contract z a).frozen v := by
  change (if (d.read v).frozen then true else e.blockedAt (d.read v).owner) =
    Charge.freeze Y.forest Y.frozen J.frozen v
  rw [BudgetCode.freeze_at,hu.frozen]
  congr 1
  by_cases hv : Y.forest.active v = true
  · rw [BudgetCode.lockBit,dite_eq_left hv,hu.name _ v (Y.cover.owner_mem v hv)]
    exact he.blocked _
  · have h : (d.read v).owner = none := by
      cases hm : (d.read v).owner with
      | none => rfl
      | some t => exact (hv (by rw [← hu.live v,hm];rfl)).elim
    rw [BudgetCode.lockBit,dite_eq_right hv,h]
    rfl

theorem transported {A B : Support m} (t : Tree A) (h : A = B) :
    (h ▸ t : Tree B).root = t.root ∧
    (h ▸ t : Tree B).parent = t.parent := by
  subst B
  exact ⟨rfl,rfl⟩

theorem assigned (hu : Describes d Y) (he : e.Observed z a) (hv : P.shape r v = true) :
    (e.row d v).owner = some (P.tree r).root ∧
    (e.row d v).parent = (P.tree r).parent v := by
  have hd : P.D v = true := P.legal.graph.partition.inside r v hv
  have hr := (P.snapshot.exact.area r v).mp hv
  simp only [row,he.live,hd,ite_true,he.ticket,hr,he.advice r]
  by_cases hc : (P.snapshot.index r.val).keep = true
  · have hS := P.snapshot.same r hc
    let i := P.legal.old.owner _ (P.snapshot.existing r hc)
    have hi : Y.forest.set i v = true := by rw [show Y.forest.set i = _ from hS];exact hv
    rw [Draft.tree,Snapshot.tree,dite_eq_left hc,ite_eq_left hc,ite_eq_left hc]
    obtain ⟨ht,hp⟩ := transported (Y.forest.tree i) hS
    rw [ht,hp,hu.parent,Y.cover.parent_on i v hi]
    exact ⟨hu.name i v hi,rfl⟩
  rw [Draft.tree,Snapshot.tree,dite_eq_right hc,ite_eq_right hc,ite_eq_right hc]
  exact ⟨rfl, (ite_eq_left hr).symm⟩

theorem live_parent (hu : Describes d Y) (he : e.Observed z a) (v : Fin m) :
    (e.row d v).owner.isSome = P.D v ∧
    (e.row d v).parent = (Draft.contract z a).cover.parent v := by
  by_cases hv : P.D v = true
  · obtain ⟨r,hr⟩ := (Draft.contract z a).cover.cover v hv
    obtain ⟨hn,hp⟩ := assigned hu he (r:=r) hr
    rw [hn,hv,(Draft.contract z a).cover.parent_on _ _ hr]
    exact ⟨rfl,hp⟩
  have hd : ¬ (Draft.contract z a).forest.active v = true := hv
  rw [Charge.Covers.parent,dite_eq_right hd]
  simp [row,he.live,hv]

theorem selected (d : Sheet m) (he : e.Observed z a) (r : P.Nodes) :
    (e.row d (P.tree r).root).selected = P.plan.select (Draft.ok z) r := by
  have hr := (P.snapshot.exact.area r _).mp (P.tree r).mem
  simp only [row,he.ticket,hr,he.advice r,he.ok r,P.select_eq,Draft.openForTests]

theorem describes {t : Sheet m} (hu : Describes d Y) (he : e.Observed z a)
    (ht : ∀ v, t.read v = e.row d v) : Describes t (Draft.contract z a) where
  live v := by rw [ht]; exact (live_parent hu he v).1
  name i v hv := by rw [ht]; exact (assigned hu he (r:=i) hv).1
  parent v := by rw [ht]; exact (live_parent hu he v).2
  frozen v := by rw [ht]; exact frozen hu he v
  selected i := by rw [ht]; exact selected d he i
  pivot i := by rw [ht]; simp only [row,he.pin];rfl

end Events
end Rank2.UniformForest
