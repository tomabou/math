import GMP.Panels.Direction.Ownership
import GMP.Time.Search.Arm

/-! A merge either reuses the old bud or changes the coordinate forest
at two pending entrances with the same parent. No new predecessor is
assigned in either case. -/

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


theorem reuse_step (ctx : HistoryAt c M s) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (diff : f.left ≠ f.right)
    (chart : Chart c M s p) (post : c.Core (c.reuse s k x y f)) :
    Advance c M s (c.reuse s k x y f) p p k := by
  let r := c.reuse s k x y f
  have age := ctx.times scan (reuse_eq diff found)
  have route := (scan.found ctx.bank found).1
  have hist := ctx.valid.2.2.1
  have state := hist.tracked
  have ent := hist.walks.entry hist.simple state.dormant state.names found
  have bud := state.names.inherit_of_entry state.exits state.dormant hist.simple
    found diff route.known ent
  have stay (z) (l : s.labeled z = true) : c.height r z = c.height s z :=
    congrArg (Path.level c.real)
      (State.install_old (c:=c) (paths:=s.armsPath f x y) (ret:=none)
        (State.old_batch (c:=c) (f:=f) l)).1
  refine ⟨Physical.reuse chart k x y f,age.prior,stay,fun _ a => a,
    fun z e => stay _ (ctx.local_table.ord.pred z e),?_,
    register_time ctx post (bud.register c k x y) age.clock⟩
  intro z l off _
  have mem : z ∈ s.batch c f := by
    change (s.labeled z || (s.batch c f).contains z) = true at l
    simpa [off] using l
  have known := route.known _ (f.contains s (State.batch_mem.mp mem).1)
  exact age.late ⟨known,off⟩ known l

omit [DecidableEq V] [Fintype V] in
theorem Owners.same (old : Owners c M s p O) (tr : Advance c M s t p p k)
    (looks : ∀ z, t.known z = s.known z) (edges : t.parent = s.parent) :
    Owners c M t p O := by
  refine ⟨fun h => tr.carry (old.discovered h),
    fun h hit => tr.keep old h hit (tr.keep_at old h hit),?_,old.pair⟩
  intro z pend
  rw [edges]
  refine old.pending ⟨by rw [← looks]; exact pend.1,?_⟩
  exact Bool.eq_false_iff.mpr fun l => Bool.noConfusion ((tr.scan.mono _ l).symm.trans pend.2)

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


theorem insert_step (ctx : HistoryAt c M s) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f g)
    (chart : Chart c M s p) (post : c.Core (c.insertArm s k x y f (c.step s f g))) :
    Advance c M s (c.insertArm s k x y f (c.step s f g))
      p (patch (c.step s f g) M p (f.low.head?.getD g)) k := by
  let d := c.step s f g
  let r := c.insertArm s k x y f d
  have age := ctx.times scan (m.merge found)
  have route := (scan.found ctx.bank found).1
  have charted := Physical.arm ctx.bank scan found m
  have loc := ctx.local_table
  have sp := ctx.bank.beforeChart.space _ ctx.valid
  have reg := m.register (k:=k) loc sp route
  have ext : c.Extension s r d := m.splice.extend
  have op : Model.Step3Local d (c.tree s) (c.tree r) := m.splice.step3
  refine ⟨charted.advance chart,age.prior,fun _ l => ext.prior l,charted.known,?_,?_,
    register_time ctx post reg age.clock⟩
  · intro z seen
    have flip : r.parent z =
        if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z :=
      op.redirect z (sp.old (.inr seen)) seen
    change c.height r (r.parent z) = _
    rw [flip]
    split
    · next yes => rw [ext.level _ (.inr rfl),ext.toSplice.level_tip,yes.2]
    exact ext.prior (loc.ord.pred _ seen)
  intro z l off nz
  have no : z ≠ d.tip := fun eq => nz (eq.symm ▸ patch_tip charted.ok)
  have row : z ∈ (s.pivot d).batch c f := by
    change ((s.pivot d).labeled z || ((s.pivot d).batch c f).contains z) = true at l
    simpa [State.pivot,no,off] using l
  have known := route.known _ (f.contains s (State.batch_mem.mp row).1)
  exact age.late ⟨known,off⟩ (charted.known _ known) l

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


/-- The two codes used in a pivot have a common owner. -/
structure Heads (d : Step2 V) (M : V → V → Bit) (p : V → Physical.Code V) (b : V)
    (O : V → Option V) : Prop where
  left : ∃ u, p d.g = unit u ∧ O u = some d.c
  right : shift d M p b = true → ∃ v, p b = unit v ∧ O v = some d.c

theorem heads (old : Owners c M s p O) (core : c.Core s)
    (chart : Chart c M s p) (ins : Insertion c s t d b)
    (branch : c.model.Branch s (c.tree s) d) :
    Heads d M p b O := by
  have each (z) (inside : d.inside z = true) (hit : Adj s.A z d.c) :
      Pending s z ∧ s.parent z = d.c := by
    have u := ins.ok.old_of_adj hit
    obtain ⟨e,_,un⟩ := core.ord.child branch u inside hit
    exact ⟨⟨(branch.ancestor _ u inside).1,Bool.eq_false_iff.mpr un⟩,e⟩
  have names (z) (inside : d.inside z = true) (hit : Adj s.A z d.c) :
      ∃ u, p z = unit u ∧ O u = some d.c := by
    obtain ⟨pending,e⟩ := each _ inside hit
    rw [← e]
    exact old.pending pending
  refine ⟨names _ ins.ok.gone ins.ok.arc.symm,?_⟩
  intro on
  obtain ⟨_,inner,hit⟩ := (shift_iff ins.ok chart.sound ins.whole).mp on
  exact names _ inner hit

omit [Fintype V] in
theorem Heads.patched (mate : Heads d M p b O) (old : ∀ {x u v},
    p x = (some u,some v) → ∃ a, O u = some a ∧ O v = some a)
    (hit : patch d M p b x = (some u,some v)) : ∃ a, O u = some a ∧ O v = some a := by
  obtain ⟨z,eq,own⟩ := mate.left
  unfold patch at hit
  split at hit
  · exact old hit
  split at hit
  · simp [nil] at hit
  split at hit
  · next both =>
    obtain ⟨w,same,assigned⟩ := mate.right both.2
    rw [eq,same] at hit
    change (some w,some z) = (some u,some v) at hit
    cases hit
    exact ⟨_,assigned,own⟩
  exact old hit

omit [Fintype V] in
theorem Heads.moved (mate : Heads d M p b O)
    (hit : Uses (patch d M p b x) u) :
    Uses (p x) u ∨ (O u = some d.c ∧ (x = d.bud ∨ x = b ∧ shift d M p b = true)) := by
  obtain ⟨z,eq,own⟩ := mate.left
  have own' (use : Uses (p d.g) u) : O u = some d.c := by
    rw [eq,uses_unit] at use
    exact use ▸ own
  unfold patch at hit
  split at hit
  · next e => exact .inr ⟨own' hit,.inl e⟩
  split at hit
  · exact (uses_nil hit).elim
  split at hit
  · next e =>
    rcases uses_both hit with l|r
    · left
      rwa [e.1]
    exact .inr ⟨own' r,.inr e⟩
  exact .inl hit

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


/-- An ordinary arm insertion copies an existing owner to the new
pending bud. The newly stored difference joins two units with that owner. -/
theorem Owners.ordinary (old : Owners c M s p O)
    (core : c.Core s) (chart : Chart c M s p) (ins : Insertion c s t d b)
    (branch : c.model.Branch s (c.tree s) d)
    (reg : s.Register t k d.inside d.bud)
    (op : Model.Step3Local d (c.tree s) (c.tree t))
    (tr : Advance c M s t p (patch d M p b) k) :
    Owners c M t (patch d M p b) O := by
  have pair := heads old core chart ins branch
  refine ⟨fun assn => tr.carry (old.discovered assn),?_,?_ ,fun a => pair.patched old.pair a⟩
  · intro u a z claim used
    apply tr.keep old claim used
    rcases pair.moved used with oldUse|⟨common,rel⟩
    · exact tr.keep_at old claim oldUse
    obtain rfl : a = d.c := Option.some.inj (claim.symm.trans common)
    rcases rel with rfl|⟨rfl,on⟩
    · exact congrArg (c.height t) op.first
    obtain ⟨_,inside,hit⟩ := (shift_iff ins.ok chart.sound ins.whole).mp on
    have prior := ins.ok.old_of_adj hit
    have seen : s.known z = true := (branch.ancestor _ prior inside).1
    have par : s.parent z = d.c := (core.ord.child branch prior inside hit).1
    rw [tr.parents z seen,par,tr.stay _ branch.root]
  intro z pend
  by_cases bud : z = d.bud
  · subst z
    rw [patch_bud,show t.parent d.bud = d.c from op.first]
    exact pair.left
  have out : d.inside z = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.noConfusion ((reg.assign _ yes bud).symm.trans pend.2)
  have prior := ins.ok.outside out
  have known : s.known z = true :=
    ((op.known _ pend.1).resolve_right (not_or.mpr prior)).2
  have par : t.parent z = s.parent z :=
    (op.redirect _ prior known).trans (ite_eq_right fun h => Bool.noConfusion (out.symm.trans h.1))
  rw [patch_out ins.ok out,par]
  exact old.pending ⟨known,Bool.eq_false_iff.mpr fun l =>
    Bool.noConfusion ((ins.mono _ l).symm.trans pend.2)⟩

theorem Owners.insert (old : Owners c M s p O)
    (ctx : HistoryAt c M s) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f g)
    (chart : Chart c M s p) (post : c.Core (c.insertArm s k x y f (c.step s f g))) :
    Owners c M (c.insertArm s k x y f (c.step s f g))
      (patch (c.step s f g) M p (f.low.head?.getD g)) O :=
  old.ordinary ctx.local_table.toCore chart (Physical.arm ctx.bank scan found m)
    m.branch (m.register ctx.local_table (ctx.bank.beforeChart.space _ ctx.valid)
      (scan.found ctx.bank found).1) m.splice.step3 (insert_step ctx scan found m chart post)

end GMP.Panels.Chronicle
