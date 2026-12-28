import GMP.Panels.Direction.Arms
import GMP.Time.Search.NoPast

/-! **Initial discovery.** The scan meets a virgin line at the
current round. A pending unit is invisible below its predecessor.
Unchanged old coordinates keep their discovery and price data. -/

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


/-- The source label and the line met in an actual growth step.
The matching flag of the late label is irrelevant to the argument. -/
structure Nursery (c : Config V) (M : V → V → Bit) (s : State V Bit)
    (k : ℕ) (x y : V) : Prop where
  ctx : HistoryAt c M s
  grow : Discovery c s k x y
  apt : y ∈ c.input
  different : c.mate y ≠ y

namespace Nursery

variable (w : Nursery c M s k x y)
include w

theorem listed : s.labeled x = true ∧ c.height s x = k := by
  obtain ⟨_,slot⟩ := w.grow.slot
  exact w.grow.core.ord.slots _ _ _ slot

theorem unknown (hit : (c.model (F:=Bit)).line y z) :
    c.model.unseen s z = true := by
  obtain ⟨a,b⟩ := w.grow.line.fresh _ hit
  simp [Config.model,Config.interface,a,b]

theorem stage : c.ParentStage s k := by
  obtain ⟨_,_,j,bounds,_,age⟩ := w.ctx.stage
  obtain ⟨a,slot⟩ := w.grow.slot
  obtain ⟨b,inp⟩ := List.mem_iff_getElem?.mp w.apt
  have small : j ≤ k := bounds.2 k a b
    ⟨x,y,slot,inp,w.unknown (.inl rfl),w.grow.hit⟩
  exact fun z known => (age z known).trans small

theorem first_contact (chart : Chart c M s p) (hit : (c.model (F:=Bit)).line y z)
    (e : Adj s.A x z) : value M (p x) (unit z) ≠ 0 := by
  rw [chart.unseen w.grow.core w.listed.1 (w.unknown hit),bit_ne]
  exact e

theorem olds (mask : V → Bool) (line : (c.model (F:=Bit)).line y z) :
    (c.make s x y mask).old z := by
  have real : c.real z = true := line.elim (fun a => a ▸ w.grow.real) (fun a => a ▸ w.grow.mate)
  have no (b : Bool) : z ≠ c.reserve s.used b := by
    intro eq
    rw [eq,w.grow.space.dummy] at real
    contradiction
  exact ⟨no _,no _⟩

theorem growth (d : Step2 V) (made : d = c.make s x y (c.pair y)) :
    c.Splice s d := by
  subst d
  have loc := w.ctx.local_table
  have sp := w.grow.space
  refine ⟨loc.budget,w.listed.1,fun _ a => sp.old (.inl a),sp.dummy _,sp.dummy _,?_⟩
  intro z hz hit
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp hit
  have used := (loc.paths z hz v hv).symm
  obtain ⟨a,b⟩ := w.grow.line.away used
  have old := sp.old (y:=y) (u:=x) (mask:=c.pair y) used
  simp [make,Step2.old] at old
  simp [make,pair,a,b,old] at e
end Nursery

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


theorem untouched (chart : Chart c M t p) (valid : c.ChartSource t)
    (core : c.Core t) (seen : t.known u = true)
    (pred : c.height t (t.parent u) = k)
    (floor : c.height t (t.parent (t.block u)) = k)
    (named : t.known (t.block u) = true)
    (lab : t.labeled z = true) (lt : c.height t z < k) :
    value M (p z) (p u) = 0 := by
  rw [value_symm]
  by_contra nz
  by_cases eq : t.block u = t.block z
  · have r := valid.1.2.2.label _ lab
    rw [floorRank,← eq] at r
    have le : c.height t (t.parent (t.block u)) ≤ c.height t z :=
      core.ord.monotone _ _ (core.ord.pred _ named) lab r
    exact lt.not_ge (floor ▸ le)
  rw [chart.sound eq] at nz
  have arc := bit_ne.mp nz
  have le : c.height t (t.parent u) ≤ c.height t z :=
    core.ord.monotone _ _ (core.ord.pred _ seen) lab (core.ord.so1 _ _ seen lab arc)
  exact lt.not_ge (pred ▸ le)

theorem waiting (chart : Chart c M t p) (ctx : HistoryAt c M t)
    (pend : Pending t u) (h : c.height t (t.parent u) = k)
    (lab : t.labeled z = true) (lt : c.height t z < k) :
    value M (p z) (p u) = 0 := by
  have eq := ctx.valid.2.2.1.tracked.names.waiting _ pend.2
  exact untouched chart ctx.valid ctx.local_table.toCore pend.1 h
    (by rwa [eq]) (by rw [eq]; exact pend.1) lab lt

namespace Nursery

variable (w : Nursery c M s k x y)
include w

theorem quiet_birth (chart : Chart c M s p) (post : HistoryAt c M t)
    (tr : Advance c M s t p q k)
    (pend : Pending t a) (eq : q a = unit y) (owner : t.parent a = x)
    (seen : t.known y = true) (age : c.height t (t.parent y) = k) :
    Discovered c M t q y x := by
  have e := (tr.stay _ w.listed.1).trans w.listed.2
  refine ⟨seen,tr.scan.mono _ w.listed.1,age.trans e.symm,?_,?_⟩
  · rw [tr.scan.fixed _ w.listed.1]
    exact w.first_contact chart (.inl rfl) (edge_iff.mp w.grow.hit)
  rw [e,← eq]
  exact fun _ h l => waiting tr.scan.chart post pend (by rwa [owner]) h l

end Nursery

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


open scoped Classical

/-- Assign precisely the newly reached original units. -/
noncomputable def assign (O : V → Option V) (F : V → Prop) (x : V) (u : V) : Option V :=
  if F u then some x else O u

omit [DecidableEq V] [Fintype V] in
theorem Owners.add (old : Owners c M s p O) (chart : Chart c M s p)
    (forest : Charted.Forest c p) (tr : Advance c M s t p q k)
    (x : V) (pos : c.height t x = k)
    (F : V → Prop) (unseen : ∀ u, F u → s.known u = false ∧ s.labeled u = false)
    (owned : ∀ u, F u → Discovered c M t q u x)
    (target : ∀ z u, Uses (q z) u →
      Uses (p z) u ∨ F u ∧ c.height t (t.parent z) = k)
    (waiting : ∀ z, Pending t z →
      (Pending s z ∧ t.parent z = s.parent z ∧ q z = p z) ∨
        (∃ u, F u ∧ q z = unit u ∧ t.parent z = x))
    (paired : ∀ z u v, q z = (some u,some v) →
      p z = (some u,some v) ∨ F u ∧ F v) :
    Owners c M t q (assign O F x) := by
  have keep {u a} (e : O u = some a) : assign O F x u = some a := by
    have known := (old.discovered e).seen
    rw [assign,ite_eq_right (fun f => Bool.noConfusion (known.symm.trans (unseen u f).1)),e]
  refine ⟨?_,?_,?_,?_⟩
  · intro u a eq
    unfold assign at eq
    split at eq
    · next f =>
      cases eq
      exact owned u f
    exact tr.carry (old.discovered eq)
  · intro u a z eq hit
    unfold assign at eq
    split at eq
    · next f =>
      cases eq
      have label := owned u f
      have no (l : s.labeled z = true) : False := by
        rw [tr.scan.fixed _ l] at hit
        have e := old.singleton chart forest (unseen u f).1 hit
        exact Bool.noConfusion (l.symm.trans (e.symm ▸ (unseen u f).2))
      refine tr.occurrence label hit pos.le ?_ (fun l => (no l).elim)
      rcases target _ _ hit with atOld|⟨_,day⟩
      · rw [old.singleton chart forest (unseen u f).1 atOld,label.height]
      exact day.trans pos.symm
    next off =>
      have use := (target _ _ hit).resolve_right (fun yes => off yes.1)
      exact tr.keep old eq hit (tr.keep_at old eq use)
  · intro z pending
    rcases waiting _ pending with ⟨oldPending,e,entry⟩|⟨u,f,entry,e⟩
    · obtain ⟨u,same,yes⟩ := old.pending oldPending
      exact ⟨u,entry.trans same,e.symm ▸ keep yes⟩
    exact ⟨u,entry,by rw [e,assign,ite_eq_left f]⟩
  intro z u v code
  rcases paired _ _ _ code with prior|⟨fu,fv⟩
  · obtain ⟨a,l,r⟩ := old.pair prior
    exact ⟨_,keep l,keep r⟩
  exact ⟨x,ite_eq_left fu,ite_eq_left fv⟩

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


namespace Nursery

variable (w : Nursery c M s k x y)
include w

theorem plain_step (chart : Chart c M s p) :
    Advance c M s (c.discover s k x y false) p p k := by
  let r := c.discover s k x y false
  have stay (z) (l : s.labeled z = true) : c.height r z = c.height s z := by
    simp [r,discover,height,lower,prepare,(w.grow.line.away (.inl l)).2]
  refine ⟨w.grow.plain chart,w.stage,stay,?_,?_,?_,?_⟩
  · intro z old
    exact Bool.or_eq_true_iff.mpr (.inl old)
  · intro z known
    obtain ⟨e,f⟩ := w.grow.line.away (.inr known)
    have eq : r.parent z = s.parent z := by simp [r,discover,lower,prepare,pair,e,f]
    exact (congrArg (c.height r) eq).trans (stay _ (w.grow.core.ord.pred _ known))
  · intro z l notYet _
    have a : z = c.mate y := by simpa [discover,lower,prepare,notYet] using l
    subst z
    have pre : Path.At c.real (s.path x) k := w.listed.2 ▸ w.grow.core.mass _ w.listed.1
    have ht : c.height r (c.mate y) = k + 1 := by
      simpa [height,r,discover,lower] using (pre.lower w.grow.real w.grow.mate).level
    exact ht ▸ Nat.lt_succ_self _
  exact fun H mh z mz => .inl ⟨w.ctx.cover mh mz,mh,rfl⟩

theorem plain (old : Owners c M s p O) (chart : Chart c M s p)
    (forest : Charted.Forest c p) (post : HistoryAt c M (c.discover s k x y false)) :
    ∃ O', Owners c M (c.discover s k x y false) p O' := by
  let r := c.discover s k x y false
  have tr := w.plain_step chart
  have pos := (tr.stay _ w.listed.1).trans w.listed.2
  have pend : Pending r y := by
    have unstated := (w.grow.line.fresh y (.inl rfl)).2
    simp [Pending,r,discover,lower,prepare,pair,unstated,w.different.symm]
  have par : r.parent y = x := by simp [r,discover,lower,prepare,pair]
  have raw := chart.unknown _ (w.grow.line.fresh y (.inl rfl)).1
  have seen := w.quiet_birth chart post tr pend raw par pend.1
    ((congrArg (c.height r) par).trans pos)
  refine ⟨_,old.add chart forest tr x pos (· = y) ?_ ?_ (fun _ _ a => .inl a) ?_
    (fun _ _ _ a => .inl a)⟩
  · rintro _ rfl
    exact w.grow.line.fresh _ (.inl rfl)
  · rintro _ rfl
    exact seen
  intro z fresh
  by_cases atY : z = y
  · subst z
    exact .inr ⟨y,rfl,raw,par⟩
  have ne : z ≠ c.mate y := by
    intro e
    have l : r.labeled z = true := by simp [r,discover,lower,e]
    exact Bool.noConfusion (l.symm.trans fresh.2)
  have prior := fresh.1
  have off := fresh.2
  left
  exact ⟨⟨by simpa [discover,lower,prepare,pair,atY,ne] using prior,
    by simpa [discover,lower,prepare,ne] using off⟩,by simp [discover,lower,prepare,pair,atY,ne],rfl⟩
end Nursery

end GMP.Panels.Chronicle
