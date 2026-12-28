import GMP.Time.Search.Projection
import GMP.Time.Search.Mutations

/-!
# Projected paths at a Join operation

The old suffix after an arriving upper name is the same after the
numerical pivot. The parent projection used by the gate is taken
before redirection. All the gate arguments are consequently available
before the operation, including in a simultaneous batch.
-/

namespace GMP.Search.Routes

open UMP UMP.HI UMP.HI.Config Ordered.Input
open scoped symmDiff

variable {n m : ℕ} {x y z g : Node n m} {k : ℕ}
  {F : Type} [Field F] [DecidableEq F] {A : PairMatrix F n m}
  {s : UMP.Selection m} {t w : State (Node n m) F}
  {d : Step2 (Node n m)} {f : Fork (Node n m)}

theorem mark_zero (h : (config A s).real x = false) : mark x = ∅ := by
  rcases x with ⟨j,b⟩|x
  · cases h
  rfl

theorem project_splice (h : (config A s).Splice t d) :
    project [d.bud,d.tip] = ∅ := by
  simp [project,mark_zero h.bud,mark_zero h.tip]

theorem project_keep (h : (config A s).Splice t d) (lab : t.labeled x = true) :
    project ((t.pivot d).path x) = project (t.path x) := by
  simp only [State.pivot,State.liftPath,ite_eq_right (h.fresh _ lab).2]
  split
  · next hit =>
    rw [Path.splice,project_append,project_append,project_splice h,empty_right,
      ← project_append,← h.meet _ lab hit]
  rfl

theorem project_tip (h : (config A s).Splice t d) :
    project ((t.pivot d).path d.tip) = project (t.path d.c) := by
  simp only [State.pivot,State.liftPath,ite_true,project_append,project_splice h,empty_right]

omit [Field F] [DecidableEq F] in
theorem arms (px : project (w.path x) = project (t.path x))
    (py : project (w.path y) = project (t.path y))
    (tail : suffix (w.path (chosen f x y z)) z = suffix (t.path (chosen f x y z)) z)
    (pre : ∃ b, t.path (chosen f x y z) = t.path (t.parent z) ++ z :: b ∧
      z ∉ t.path (t.parent z)) :
    project (w.armsPath f x y z) =
      (project (t.path x) ∆ project (t.path y)) ∆ project (t.path (t.parent z)) := by
  obtain ⟨b,eq,fresh⟩ := pre
  have tailProj : project (suffix (w.path (chosen f x y z)) z) ∆ mark z =
      project (t.path (chosen f x y z)) ∆ project (t.path (t.parent z)) := by
    rw [tail,eq,project_suffix fresh]
  unfold State.armsPath
  split
  · next h =>
    simp only [chosen,ite_eq_left h] at tailProj
    change project (w.path y ++ (suffix (w.path x) z).reverse ++ [z]) = _
    rw [project_append,project_append,project_reverse,project,project,empty_right,
      symmDiff_assoc,tailProj,py]
    ac_rfl
  · next h =>
    simp only [chosen,ite_eq_right h] at tailProj
    change project (w.path x ++ (suffix (w.path y) z).reverse ++ [z]) = _
    rw [project_append,project_append,project_reverse,project,project,empty_right,
      symmDiff_assoc,tailProj,px,symmDiff_assoc]

theorem path_prefix (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arr : arrivals t f z) :
    ∃ b, t.path (chosen f x y z) = t.path (t.parent z) ++ z :: b ∧
      z ∉ t.path (t.parent z) := by
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  have route := (scan.found bank found).1
  obtain ⟨_,_,_,cursor,_,_,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cursor.good
  obtain ⟨forest,orig⟩ := cursor.good.2.2
  obtain ⟨b,eq,fr,_⟩ := cursor.good.1.1.entry.decompose forest orig
    (core.ord.slots _ _ _ high).1 (core.ord.slots _ _ _ low).1 found route.known arr
  exact ⟨b,eq,fr⟩

theorem reuse_arrival (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arr : arrivals t f z) :
    project (((config A s).reuse t k x y f).path z) =
      (project (t.path x) ∆ project (t.path y)) ∆ project (t.path (t.parent z)) := by
  have mem : z ∈ t.batch (config A s) f := State.batch_mem.mpr arr
  simp only [Config.reuse,State.join,State.install,ite_eq_left mem]
  exact arms rfl rfl rfl (path_prefix scan found arr)

theorem insertion_arrival (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (new : (config A s).NewArm t f g) (arr : arrivals t f z) :
    project (((config A s).insertArm t k x y f ((config A s).step t f g)).path z) =
      (project (t.path x) ∆ project (t.path y)) ∆ project (t.path (t.parent z)) := by
  have prior := path_prefix scan found arr
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  have route := (scan.found bank found).1
  obtain ⟨_,_,_,cursor,_,_,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cursor.good
  have space := bank.beforeChart.space _ cursor.good
  let d := (config A s).step t f g
  have hx : t.labeled x = true := (core.ord.slots _ _ _ high).1
  have hy : t.labeled y = true := (core.ord.slots _ _ _ low).1
  have hz : d.old z := space.old (.inr (route.known _ (f.contains _ arr.1)))
  have mem : z ∈ (t.pivot d).batch (config A s) f := State.batch_mem.mpr
    ⟨arr.1,by simp [State.pivot,arr.2,hz.2]⟩
  have l : t.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  have path := (State.install_new (s := t.pivot d) (c := config A s) (paths := (t.pivot d).armsPath f x y)
    (ret := some (d.g,d.bud)) mem).1
  exact (congrArg project path).trans <|
    arms (project_keep new.splice hx) (project_keep new.splice hy)
      (new.tail space route arr l) prior

end GMP.Search.Routes

