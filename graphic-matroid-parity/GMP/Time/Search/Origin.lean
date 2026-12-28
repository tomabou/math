import GMP.Time.Search.Absorb

/-!
# Propagating the source of each new path

A splice preserves the old source even when the splice reaches the
first vertex of a path. For the two upper arms, both old paths have
the same source by the guard of a merger.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {V : Type} {c : Config V} {t : State V Bit} {x y z g : V} {f : Fork V}
  {k : ℕ} {u : Step2 V}

theorem first_append {a : List V} (ne : a ≠ []) (b : List V) :
    (a ++ b).head? = a.head? := by
  cases a
  · contradiction
  rfl

theorem first_twice {a : List V} (ne : a ≠ []) (b d : List V) :
    (a ++ b ++ d).head? = a.head? := by rw [List.append_assoc,first_append ne]

variable [DecidableEq V]

theorem arm_first (t : State V Bit) (hx : t.path x ≠ []) (hy : t.path y ≠ [])
    (same : (t.path x).head? = (t.path y).head?) (f : Fork V) (z : V) :
    (t.armsPath f x y z).head? = (t.path x).head? := by
  unfold State.armsPath
  split
  · exact (first_twice hy _ _).trans same.symm
  exact first_twice hx _ _

theorem first_splice (paths : Config.Forest t) (a : c.Splice t u)
    (lz : t.labeled z = true) :
    ((t.pivot u).path z).head? = (t.path z).head? := by
  have non := paths.paths _ a.anchor
  simp only [State.pivot,State.liftPath,ite_eq_right (a.fresh z lz).2]
  split
  · next hit =>
    rw [Path.splice,first_twice non,a.meet _ lz hit,first_append non]
  rfl

variable [Fintype V]

theorem same_path (h : c.MergeScan t k x y) :
    (t.path x).head? = (t.path y).head? := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := h
  simpa [Config.model,Config.interface] using e

theorem reuse_head (bank : c.Bank) (scan : c.MergeScan t k x y)
    (hz : z ∈ batch c t f) :
    ((c.reuse t k x y f).path z).head? = (t.path x).head? := by
  have paths := scan.step.ready.good.2.2.1
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  have inArm : z ∈ t.batch c f := State.batch_mem.mpr (mem_batch.mp hz)
  change (if z ∈ t.batch c f then t.armsPath f x y z else t.path z).head? = _
  rw [ite_eq_left inArm]
  exact arm_first _ (paths.paths _ lx) (paths.paths _ ly) (same_path scan) _ _

theorem insert_head (bank : c.Bank) (scan : c.MergeScan t k x y)
    (found : t.fork x y = some f) (arm : c.NewArm t f g)
    (hz : z ∈ batch c t f ++ [(c.step t f g).tip]) :
    ((c.insertArm t k x y f (c.step t f g)).path z).head? = (t.path x).head? := by
  have paths := scan.step.ready.good.2.2.1
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  let d := c.step t f g
  let w := t.pivot d
  have oldX : (w.path x).head? = (t.path x).head? := first_splice paths arm.splice lx
  have oldY : (w.path y).head? = (t.path y).head? := first_splice paths arm.splice ly
  have joint : (w.path x).head? = (w.path y).head? :=
    oldX.trans ((same_path scan).trans oldY.symm)
  change (if z ∈ w.batch c f then w.armsPath f x y z else w.path z).head? = _
  rcases List.mem_append.mp hz with arr|tip
  · have known := (scan.found bank found).1.known _ (f.contains _ (mem_batch.mp arr).1)
    have gone : d.old z := (bank.beforeChart.space _ scan.step.ready.good).old (.inr known)
    have enter : z ∈ w.batch c f := State.batch_mem.mpr
      ⟨(mem_batch.mp arr).1,by simp [w,State.pivot,(mem_batch.mp arr).2,show z ≠ d.tip from gone.2]⟩
    have nx : w.path x ≠ [] := by
      intro e
      exact paths.paths _ lx (List.head?_eq_none_iff.mp (by rw [← oldX,e]; rfl))
    have ny : w.path y ≠ [] := by
      intro e
      exact paths.paths _ ly (List.head?_eq_none_iff.mp (by rw [← oldY,e]; rfl))
    rw [ite_eq_left enter,arm_first w nx ny joint,oldX]
  have eq : z = d.tip := List.mem_singleton.mp tip
  subst z
  have entered : w.labeled d.tip = true := by simp [w,State.pivot]
  have inside : d.inside x = true := arm.inside (scan.found bank found).1.left
  have splitX := arm.splice.meet x lx (List.any_eq_true.mpr ⟨x,paths.walks.last lx,inside⟩)
  have ne : t.path d.c ≠ [] := paths.paths _ arm.splice.anchor
  rw [ite_eq_right (State.old_batch entered)]
  change (t.liftPath d d.tip).head? = _
  rw [State.liftPath,ite_eq_left rfl,first_append ne]
  exact (congrArg List.head? splitX).trans (first_append ne _) |>.symm

end GMP.Search.Change
