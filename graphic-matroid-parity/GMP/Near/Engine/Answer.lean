import GMP.Near.Engine.Batch

/-!
# Local catalog obligations and the common external interface

The same applications can use either representation of a direct
list. Rates and the ledger family carry proof information only.
There is one shared resident graph through all numerical epochs.
-/

namespace GMP.Near.Engine

open GMP.Near.Catalog (Local Ledger)
open GMP.Near.Short (Columns Menu)
open GMP.Near.Bins (Snapshot Network Cuts Depot)
open GMP.Near.Pure (Values)

structure Machine (E D T H : Type) where
  f : Bool
  rev : Bool
  ports : Ports E
  lists : Local E D T H Columns

structure Rates where
  basic : Aggregate.Constants
  gather : ℕ

variable {E D T H : Type} {k : ℕ}

def Machine.method (p : Machine E D T H) (k : ℕ) := Pure.graph p.f k

structure Uniform (p : Machine E D T H) (k : ℕ) (h : Rates) : Prop where
  common : Pure.Uniform p.f k p.ports.read p.ports.gate h.basic
  gather : Catalog.GatherBound p.ports.pick h.gather

theorem uniform (p : Machine E D T H) (k : ℕ) : ∃ h, Uniform p k h := by
  obtain ⟨u,h⟩ := Pure.uniform p.f k p.ports.read p.ports.gate
  obtain ⟨g,r⟩ := Catalog.gather_bound p.ports.pick
  exact ⟨⟨u,g⟩,h,r⟩

def blank : Values := fun _ _ => 0

abbrev Book (E T H : Type) := Values → Ledger E T H

structure Frame (E T H : Type) where
  N : Network
  z : Depot
  book : Book E T H

structure Service (p : Machine E D T H) (h : Rates) (x : Batch k)
    (c J : ℕ) (F : Frame E T H) : Prop where
  money : ∀ v, (F.book v).money = (F.book blank).money
  cold : ∀ v, (F.book v).stored = (F.book blank).stored
  start : ∀ S V U v B P, Phase x p.ports c S V U v B P →
    ∀ d, ∃ W, Catalog.StartLaw p.lists (F.book v) F.z S U d W ∧
      ∀ d', Short.Ordered U F.z d' →
      Catalog.statePrice h.basic.bins F.z U d' h.gather B W P ≤ x.epoch J
  stop : ∀ v, Catalog.StopLaw p.lists (F.book v)
  answer : ∀ S U v e q j cols P, Question p.f p.rev x p.ports S U v e q j cols P →
    ∀ d, Short.Ordered U F.z d → S.valid e →
    Catalog.Direct p.lists (F.book v) U d S e cols j x.s q F.N.g P
  cost : ∀ v, Catalog.queryPrice h.basic.static h.basic.bins.cache h.basic.route
    (Near.width x.n) (F.book v).fee ≤ x.fee J

structure Resident (p : Machine E D T H) (h : Rates) (x : Batch k)
    (c J : ℕ) (F : Frame E T H) : Prop where
  ready : Near.Ready x.s
  uniform : Uniform p k h
  formed : Aggregate.Formed (p.method k) h.basic.static x.s x.r F.N
  records : Bins.Records (Aggregate.feed F.N.g x.r) (Bins.file F.z)
  service : Service p h x c J F

def Offer (p : Machine E D T H) (h : Rates) (x : Batch k)
    (c J : ℕ) (N : Network) (z : Depot) (b : Ledger E T H) (P : ℕ) :=
  (∃ u : Book E T H, b = u blank ∧ Service p h x c J ⟨N,z,u⟩) ∧
  Aggregate.material x.s x.r N h.basic.static h.basic.bins.start + P + 1 ≤ J*x.amount

def Supplied (p : Machine E D T H) (h : Rates) (x : Batch k)
    (c J : ℕ) (d : D) :=
  Catalog.Provision (p.method k) h.basic.static x.s x.r p.lists d (Offer p h x c J)

end GMP.Near.Engine

/-!
# Persistent state of the checked catalog

Logical cuts, the registration file and the ledger live in the
proof. None of them are additional inputs or hidden read oracles.
-/

namespace GMP.Near.Engine

open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Short (Menu)
open GMP.Near.Pure (Values)

variable {E D T H : Type} {k : ℕ}
    {p : Machine E D T H} {h : Rates} {x : Batch k} {c J : ℕ}
    {F : Frame E T H} {V U : Menu} {S R : Snapshot E}
    {v : Values} {e e' : E}

def Frame.cold (F : Frame E T H) (p : Machine E D T H) (x : Batch k) (S : Snapshot E)
    (V : Menu) (w : Frozen (p.method k) T) (e : E) :=
  ∃ d, Short.Supplied F.z V.cuts V.width d ∧
    Catalog.Staged (p.method k) x.s F.N F.z (F.book blank) S d (Catalog.put (w,e))

def Frame.hot (F : Frame E T H) (p : Machine E D T H) (h : Rates) (x : Batch k)
    (S : Snapshot E) (U : Menu) (v : Values) (w : Live (p.method k) H) (e : E) :=
  ∃ d, Catalog.Running (p.method k) x.s F.N F.z (F.book v) h.basic.bins S U d
    (Catalog.set (w,e))

def Frame.stored {m : Method k} (F : Frame E T H) (h : Rates) (w : Frozen m T) :=
  frozenCredit (F.book blank) h.basic.bins w

def Frame.active {m : Method k} (F : Frame E T H) (h : Rates) (v : Values) (w : Live m H) :=
  liveCredit (F.book v) h.basic.bins w

variable {w : Frozen (p.method k) T} {y : Live (p.method k) H}

theorem Frame.cold_update (a : F.cold p x S V w e) (step : Changes S R) (ok : R.valid e') :
    F.cold p x R V w e' := by
  obtain ⟨d,old,now⟩ := a
  exact ⟨d,old,now.update step ok⟩

theorem Frame.hot_update (a : F.hot p h x S U v y e) (step : Changes S R) (ok : R.valid e') :
    F.hot p h x R U v y e' := by
  obtain ⟨d,now⟩ := a
  exact ⟨d,now.update step ok⟩

theorem Frame.cold_valid (a : F.cold p x S V w e) : S.valid e := by
  obtain ⟨_,_,now⟩ := a
  exact now.ready.valid

theorem Frame.hot_valid (a : F.hot p h x S U v y e) : S.valid e := by
  obtain ⟨_,now⟩ := a
  exact now.online.valid

theorem Resident.file (h : Resident p h x c J F) : Pure.SourceFile x.s x.r F.z :=
  Pure.sourceFile h.ready h.formed h.records

theorem Service.stored (a : Service p h x c J F) {m : Method k}
    (v : Values) (w : Frozen m T) :
    frozenCredit (F.book v) h.basic.bins w = F.stored h w := by
  rw [frozenCredit,a.money]
  rfl

theorem Service.change (a : Service p h x c J F) {m : Method k}
    {w : Catalog.Resident m E T} {d : Bins.Cuts} {u : Values}
    (old : Catalog.Staged m x.s F.N F.z (F.book u) S d w) (v : Values) :
    Catalog.Staged m x.s F.N F.z (F.book v) S d w := by
  refine ⟨old.base,old.graph,old.home,old.ready,?_⟩
  rw [a.cold v,← a.cold u]
  exact old.stored

end GMP.Near.Engine

/-!
# Four operation laws with actual input and output

All amortized prices use only the internal potential. In particular,
a successful query returns the original row number in the common
one-based answer convention, or zero if the eligible set is empty.
-/

namespace GMP.Near.Engine

open GMP.Near.Bins (Snapshot)
open GMP.Near.Short (Menu Columns)
open GMP.Near.Pure (Values)

variable {E D T H : Type} {k : ℕ}
    {p : Machine E D T H} {h : Rates} {x : Batch k} {c J : ℕ}
    {F : Frame E T H} {V U : Menu} {S : Snapshot E}
    {v : Values} {e : E} {d : D}

theorem load_spec (u : Uniform p k h) (ready : Near.Ready x.s)
    (axes : Aggregate.Admissible x.s x.r) (start : Supplied p h x c J d)
    (valid : S.valid e) :
    let y := load (p.method k) p.lists (d,x.s,x.r,e)
    y.1.2 = e ∧ ∃ F : Frame E T H, Resident p h x c J F ∧ F.cold p x S Pure.zero y.1.1 e ∧
      y.2 + F.stored h y.1.1 ≤ J*x.amount := by
  have once := Catalog.prepare_spec (p := p.method k)
      u.common.lists u.common.method ready axes valid start
  unfold load
  generalize Catalog.prepare (p.method k) p.lists (d,x.s,x.r,e) = z' at once ⊢
  obtain ⟨N,z,b,P,data,records,⟨⟨book,rfl,service⟩,budget⟩,old,eq,cost⟩ := once
  have stored := Catalog.Staged.update old (Bins.Changes.refl _) valid
  refine ⟨eq,⟨N,z,book⟩,⟨ready,u,data,records,service⟩,?_,?_⟩
  · exact ⟨_,Pure.initial (old.home ▸ old.ready.stock : Bins.Stock z),stored⟩
  exact (setup_charge eq cost).trans budget

variable {w : Frozen (p.method k) T} {y : Live (p.method k) H}

theorem Resident.begin_spec {B P : ℕ} (r : Resident p h x c J F)
    (old : F.cold p x S V w e) (phase : Phase x p.ports c S V U v B P) :
    let z := beginEpoch (p.method k) p.lists p.ports ((U.width,U.copies),w,e)
    z.1.2 = e ∧ F.hot p h x S U v z.1.1 e ∧
      z.2 + F.active h v z.1.1 ≤ F.stored h w + x.epoch J := by
  obtain ⟨d,info,staged⟩ := old
  obtain ⟨W,run,price⟩ := r.service.start _ _ _ _ _ _ phase d
  have change := Catalog.activate_spec r.uniform.common.lists r.uniform.gather
    r.records.labels (r.service.change staged v) (r.file.reads phase.reads)
    (r.file.tests phase.tests) (r.file.coherent (staged.home ▸ staged.ready.stock : Bins.Stock F.z) phase.coherent)
    (fun _ now => r.file.later info now phase.next) run
  unfold beginEpoch
  generalize Catalog.activate (p.method k) p.lists p.ports.pick p.ports.gate
    ((U.width,U.copies),Catalog.put (w,e)) = z' at change ⊢
  obtain ⟨d',here,eq,time⟩ := change
  have ok := here.update (Bins.Changes.refl S) staged.ready.valid
  have charge := start_charge eq time
  rw [r.service.stored] at charge
  exact ⟨eq,⟨d',ok⟩,charge.trans (Nat.add_le_add_left (price d' here.data) _)⟩

theorem Resident.end_spec (r : Resident p h x c J F)
    (old : F.hot p h x S U v y e) :
    let z := endEpoch (p.method k) p.lists (y,e)
    z.1.2 = e ∧ F.cold p x S U z.1.1 e ∧
      z.2 + F.stored h z.1.1 ≤ F.active h v y + 1 := by
  obtain ⟨d,here⟩ := old
  obtain ⟨staged,eq,time⟩ := Catalog.release_spec here (r.service.stop v)
  have ok := staged.update (Bins.Changes.refl S) here.online.valid
  have charge := stop_charge eq time
  rw [r.service.stored] at charge
  exact ⟨eq,⟨d,here.data.table,r.service.change ok blank⟩,charge⟩

end GMP.Near.Engine

namespace GMP.Near.Engine

open GMP.Near.Bins (Snapshot)
open GMP.Near.Short (Menu Columns)
open GMP.Near.Pure (Values)
open GMP.Near.Aggregate (Choice goal eligible)

variable {E D T H : Type} {k : ℕ}
    {p : Machine E D T H} {h : Rates} {x : Batch k} {c J : ℕ}
    {F : Frame E T H} {U : Menu} {S : Snapshot E}
    {v : Values} {e : E} {y : Live (p.method k) H}
    {q : Near.Row k} {j : Choice} {cols : Columns} {P : ℕ → Prop}

theorem Resident.probe_spec (r : Resident p h x c J F)
    (old : F.hot p h x S U v y e) (question : Question p.f p.rev x p.ports S U v e q j cols P) :
    let z := probe (p.method k) p.lists p.ports ((q,j,cols),y,e)
    z.1.1.2 = e ∧ F.hot p h x S U v z.1.1.1 e ∧
      Union.Result (goal x.s q (eligible S j.2 P)) z.1.2 ∧
      z.2 + F.active h v z.1.1.1 ≤ F.active h v y + x.fee J := by
  obtain ⟨d,here⟩ := old
  have direct := r.service.answer _ _ _ _ _ _ _ _ question _ here.data here.online.valid
  have reply := Catalog.ask_spec (p := p.method k) (rates := h.basic.bins)
    r.uniform.common.lists.price r.uniform.common.dispatch r.uniform.common.method
    r.ready r.formed.toLinked r.records (r.file.names question.names)
    here question.legal question.matchTest direct
  unfold probe
  generalize Catalog.ask (p.method k) p.lists p.ports.read
    ((q,j,cols),Catalog.set (y,e)) = z at reply ⊢
  obtain ⟨next,eq,result,time⟩ := reply
  have ok := next.update (Bins.Changes.refl S) here.online.valid
  exact ⟨eq,⟨d,ok⟩,result,(probe_charge eq time).trans (Nat.add_le_add_left (r.service.cost v) _)⟩

end GMP.Near.Engine
