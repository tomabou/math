import GMP.Panels.Direction.Growth

/-! **Immediate insertion.** The new bud and a newly installed difference
share a predecessor. The latter carries the fresh second unit and the
one just transferred to the bud. -/

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


namespace Nursery

variable (w : Nursery c M s k x y) (made : d = c.make s x y (c.pair y))
include w made

theorem imm_local :
    (c.model (F:=Bit)).ImmediateLocal (c.instant s k x y d) d (c.tree s)
      (c.tree (c.instant s k x y d)) ((c.model (F:=Bit)).line y) := by
  subst d
  exact w.grow.line.immediate (w.growth _ rfl)
    (fun z hx => w.grow.space.old (.inr hx)) (fun _ => w.olds _)
    (fun _ oz => by rw [make_old oz]; exact pair_iff) w.grow.valid.t

theorem imm_keep : c.Extension s (c.instant s k x y d) d := by
  subst d
  exact w.grow.line.extend (w.growth _ rfl)
    ⟨(w.olds _ (.inl rfl)).2.symm,(w.olds _ (.inr rfl)).2.symm⟩

theorem imm_pos : c.height (c.instant s k x y d) x = k ∧
    c.height (c.instant s k x y d) d.tip = k := by
  have ext := w.imm_keep made
  refine ⟨(ext.prior w.listed.1).trans w.listed.2,?_⟩
  rw [ext.level _ (.inr rfl),ext.toSplice.level_tip]
  exact (congrArg (c.height s) (show d.c = x by rw [made]; rfl)).trans w.listed.2

theorem imm_line (line : (c.model (F:=Bit)).line y z) :
    c.height (c.instant s k x y d) z = k+1 := by
  have pre : Path.At c.real (s.path x) k := w.listed.2 ▸ w.grow.core.mass _ w.listed.1
  have sp := w.growth _ made
  have l := pre.immediate sp.bud sp.tip w.grow.real w.grow.mate
  change Path.level c.real ((c.instant s k x y d).path z) = _
  simp only [instant,State.join,lower]
  split
  · exact l.1.level
  next ne =>
    rw [ite_eq_left ⟨line.resolve_right ne,rfl⟩]
    exact l.2.level

theorem imm_parent (line : (c.model (F:=Bit)).line y z) :
    c.height (c.instant s k x y d) ((c.instant s k x y d).parent z) = k := by
  have e : (c.instant s k x y d).parent z = d.tip := (w.imm_local made).redirect z line
  rw [e]
  exact (w.imm_pos made).2

theorem imm_bud : Pending (c.instant s k x y d) d.bud := by
  have diff : d.bud ≠ d.tip := by
    have valid : d.Valid c.base s.A := made.symm ▸ w.grow.valid
    exact fun e => valid.preserved.flip valid.bud_tip (congrArg c.base e)
  have unl : s.labeled d.bud = false := by rw [made]; exact w.grow.space.spare _
  have no : d.bud ≠ y ∧ d.bud ≠ c.mate y :=
    by
      rw [made]
      exact ⟨(w.olds _ (.inl rfl)).1.symm,(w.olds _ (.inr rfl)).1.symm⟩
  simp [Pending,instant,State.join,lower,State.pivot,unl,prepare,diff,no]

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


namespace Nursery

variable (w : Nursery c M s k x y) (made : d = c.make s x y (c.pair y))
include w made

theorem ins : Insertion c s (c.instant s k x y d) d (c.mate y) := by
  subst d
  exact w.grow.insertion

theorem imm_kind (e : d.inside z = true) (ne : z ≠ d.bud) :
    z = d.tip ∨ (c.model (F:=Bit)).line y z := by
  by_cases v : z = d.tip
  · exact .inl v
  exact .inr (((w.imm_local made).mask z ⟨ne,v⟩).mp e)

theorem imm_step (chart : Chart c M s p) :
    Advance c M s (c.instant s k x y d) p (patch d M p (c.mate y)) k := by
  let r := c.instant s k x y d
  have im := w.imm_local made
  have ext := w.imm_keep made
  have step := w.ins made
  refine ⟨step.advance chart,w.stage,fun _ l => ext.prior l,step.known,?_,?_,?_⟩
  · intro z seen
    have eq : r.parent z = s.parent z := im.parent _ seen
    exact (congrArg (c.height r) eq).trans (ext.prior (w.grow.core.ord.pred _ seen))
  · intro z l un nz
    have nt : z ≠ d.tip := fun e => nz (e.symm ▸ patch_tip step.ok)
    have line : z = c.mate y ∨ z = y := by
      simpa [instant,State.join,lower,State.pivot,prepare,un,nt] using l
    rw [w.imm_line made line.symm]
    omega
  intro H mh z mz
  change H ∈ insert (cut d.inside d.bud) s.cuts at mh
  by_cases e : H = cut d.inside d.bud
  · right
    subst H
    obtain ⟨ins,ne⟩ := State.in_cut.mp mz
    have tick : r.tick (cut d.inside d.bud) = k := by simp [r,instant,State.join]
    rw [tick]
    rcases w.imm_kind made ins ne with rfl|line
    · have par : r.parent d.tip = x := im.tp.trans (by rw [made]; rfl)
      rw [par,(w.imm_pos made).1,(w.imm_pos made).2]
      omega
    rw [w.imm_line made line,w.imm_parent made line]
    omega
  have old := (mem_insert.mp mh).resolve_left e
  exact .inl ⟨w.ctx.cover old mz,old,by simp [instant,State.join,e]; rfl⟩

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


namespace Nursery

variable (w : Nursery c M s k x y) (made : d = c.make s x y (c.pair y))
include w made

theorem inside (line : (c.model (F:=Bit)).line y z) : d.inside z = true := by
  subst d
  exact ((w.imm_local rfl).mask z (w.olds _ line)).mpr line

theorem imm_first (chart : Chart c M s p) (post : HistoryAt c M (c.instant s k x y d)) :
    Discovered c M (c.instant s k x y d) (patch d M p (c.mate y)) y x := by
  have fore : d.c = x := by rw [made]; rfl
  have head : d.g = y := by rw [made]; rfl
  have tr := w.imm_step made chart
  have root := w.imm_bud made
  exact w.quiet_birth chart post tr root
    (by rw [patch_bud,head,chart.unknown _ (w.grow.line.fresh _ (.inl rfl)).1])
    ((w.imm_local made).bp.trans fore)
    ((w.ins made).marked _ (w.inside made (.inl rfl)))
    (w.imm_parent made (.inl rfl))

theorem imm_second (chart : Chart c M s p) (post : HistoryAt c M (c.instant s k x y d))
    (on : shift d M p (c.mate y) = true) :
    Discovered c M (c.instant s k x y d) (patch d M p (c.mate y)) (c.mate y) x := by
  let t := c.instant s k x y d
  let q := patch d M p (c.mate y)
  have tr := w.imm_step made chart
  have step := w.ins made
  have first := w.imm_first made chart post
  have head : d.g = y := by rw [made]; rfl
  have pred : d.c = x := by rw [made]; rfl
  have age := (w.imm_pos made).1
  have pos := w.imm_parent made (.inr rfl)
  obtain ⟨ne,member,hit⟩ := (shift_iff step.ok chart.sound step.whole).mp on
  have seen := step.marked _ member
  refine ⟨seen,first.listed,pos.trans age.symm,?_,?_⟩
  · rw [tr.scan.fixed _ w.listed.1]
    exact w.first_contact chart (.inr rfl) (pred ▸ hit.symm)
  intro z l lt
  have old := first.prior z l lt
  have root := w.imm_bud made
  have block : t.block (c.mate y) = d.bud := by simp [t,instant,State.join,member]
  have par : t.parent d.bud = x := (w.imm_local made).bp.trans pred
  have both : value M (q z) (q (c.mate y)) = 0 :=
    untouched tr.scan.chart post.valid post.local_table.toCore seen pos
      (by rw [block,par]; exact age) (by rw [block]; exact root.1) l (lt.trans_eq age)
  have e : q (c.mate y) = Physical.both (unit (c.mate y)) (unit y) := by
    rw [show q (c.mate y) = _ from patch_old (step.ok.old_of_adj hit) ne,
      ite_eq_left ⟨rfl,on⟩,head,chart.unknown (c.mate y) (w.grow.line.fresh (c.mate y) (.inr rfl)).1,
      chart.unknown _ (w.grow.line.fresh _ (.inl rfl)).1]
  rw [e,value_symm,value_both rfl rfl,value_symm _ (unit y),old,add_zero,value_symm] at both
  exact both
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


namespace Nursery

variable (w : Nursery c M s k x y) (made : d = c.make s x y (c.pair y))
include w made

theorem immediate (old : Owners c M s p O) (chart : Chart c M s p)
    (forest : Charted.Forest c p) (post : HistoryAt c M (c.instant s k x y d)) :
    ∃ O', Owners c M (c.instant s k x y d) (patch d M p (c.mate y)) O' := by
  let t := c.instant s k x y d
  let q := patch d M p (c.mate y)
  let F : V → Prop := fun z => z = y ∨ z = c.mate y ∧ shift d M p (c.mate y) = true
  have tr := w.imm_step made chart
  have age := (w.imm_pos made).1
  have step := w.ins made
  have head : d.g = y := by rw [made]; rfl
  have pred : d.c = x := by rw [made]; rfl
  have code₁ := chart.unknown y (w.grow.line.fresh y (.inl rfl)).1
  have code₂ := chart.unknown (c.mate y) (w.grow.line.fresh _ (.inr rfl)).1
  have par : t.parent d.bud = x := (w.imm_local made).bp.trans pred
  refine ⟨_,old.add chart forest tr x age F ?_ ?_ ?_ ?_ ?_⟩
  · exact fun z f => w.grow.line.fresh z (f.imp_right And.left)
  · rintro _ (rfl|⟨rfl,e⟩)
    · exact w.imm_first made chart post
    exact w.imm_second made chart post e
  · intro z u h
    unfold patch at h
    split at h
    · next e =>
      rw [head,code₁,uses_unit] at h
      exact .inr ⟨.inl h.symm,by rw [e,par]; exact age⟩
    split at h
    · exact (uses_nil h).elim
    split at h
    · next hit =>
      right
      have line : (c.model (F:=Bit)).line y z := .inr hit.1
      refine ⟨?_,w.imm_parent made line⟩
      rw [head,code₁,code₂] at h
      rcases uses_both h with first|second
      · exact .inr ⟨(uses_unit.mp first).symm,hit.2⟩
      exact .inl (uses_unit.mp second).symm
    exact .inl h
  · intro z pend
    by_cases e : z = d.bud
    · subst z
      exact .inr ⟨y,.inl rfl,by rw [patch_bud,head,code₁],par⟩
    have im := w.imm_local made
    have out : d.inside z = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have lab : t.labeled z = true := by
        rcases w.imm_kind made yes e with rfl|rfl|eq
        · exact step.tip
        · simp [t,instant,State.join,lower]
        simp [t,instant,State.join,lower,show z = c.mate y from eq]
      exact Bool.noConfusion (lab.symm.trans pend.2)
    obtain ⟨oz,know⟩ := (im.known z pend.1).resolve_right (not_or.mpr (step.ok.outside out))
    have seen := know.resolve_right (fun zfresh =>
      Bool.noConfusion (out.symm.trans (w.inside made zfresh)))
    have fresh : s.labeled z = false := Bool.eq_false_iff.mpr fun l =>
      Bool.noConfusion ((tr.scan.mono _ l).symm.trans pend.2)
    exact .inl ⟨⟨seen,fresh⟩,im.parent z seen,patch_out step.ok out⟩
  intro z u v eq
  unfold patch at eq
  split at eq
  · rw [head,code₁] at eq
    simp [unit] at eq
  split at eq
  · simp [nil] at eq
  split at eq
  · next both =>
    rw [head,code₁,code₂] at eq
    change (some (c.mate y),some y) = (some u,some v) at eq
    cases eq
    exact .inr ⟨.inr ⟨rfl,both.2⟩,.inl rfl⟩
  exact .inl eq
end Nursery

end GMP.Panels.Chronicle
