import GMP.Time.Search.GrowImage

/-!
# Gate generation at a block contraction

Reusing a bud and tip creates gates only on the newly assigned arms.
A fresh split has one additional copy gate. All three arguments of
each arm gate are old labels, hence recording can be done before
redirecting any parent.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI UMP.HI.Config Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z g : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {f : Fork (Node n m)}

def joinPlan (x y : Node n m) (tip anchor : ℕ) : Plan :=
  (false,num x,num y,tip,anchor)

theorem scan_ends (scan : (config A s).MergeScan t k x y) :
    x ∈ labels t ∧ y ∈ labels t := by
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  obtain ⟨_,_,_,cursor,_,_,_,_,high,low,_⟩ := scan
  have core := bank.beforeChart.core _ cursor.good
  exact ⟨mem_labels.mpr (core.ord.slots _ _ _ high).1,
    mem_labels.mpr (core.ord.slots _ _ _ low).1⟩

theorem scan_parent (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (arr : arrivals t f z) :
    t.parent z ∈ labels t := by
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  have core := bank.beforeChart.core _ scan.step.ready.good
  exact mem_labels.mpr (core.ord.pred _ ((scan.found bank found).1.known _ (f.contains _ arr.1)))

theorem Diagram.reuse (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) :
    Diagram t ((config A s).reuse t k x y f) (joinPlan x y 0 0) := by
  obtain ⟨lx,ly⟩ := scan_ends scan
  refine ⟨?_,?_,?_⟩
  · intro z hz
    simp [Config.reuse,State.join,State.install,hz]
  · intro z hz
    simp only [value,Config.reuse,State.join,State.install,ite_eq_right (State.old_batch hz)]
  · intro z fresh lab
    have mem : z ∈ t.batch (config A s) f := by
      simpa [Config.reuse,State.join,State.install,fresh] using lab
    have arr : arrivals t f z := State.batch_mem.mp mem
    have out := reuse_arrival scan found arr
    simp only [value,out,joinPlan,Plan.command,Plan.tip,Plan.grow,Plan.first,Plan.second,
      (positive z).ne',Bool.false_eq_true,ite_false]
    exact Paths.Uses.upper lx ly (scan_parent scan found arr)

theorem Diagram.insert (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (new : (config A s).NewArm t f g) :
    let d := (config A s).step t f g
    Diagram t ((config A s).insertArm t k x y f d) (joinPlan x y (num d.tip) (num d.c)) := by
  intro d
  obtain ⟨lx,ly⟩ := scan_ends scan
  let w := t.pivot d
  have held (z) (h : w.labeled z = true) :
      ((config A s).insertArm t k x y f d).path z = w.path z :=
    (State.install_old (s := w) (c := config A s) (paths := w.armsPath f x y)
      (ret := some (d.g,d.bud)) (State.old_batch (f := f) h)).1
  refine ⟨?_,?_,?_⟩
  · intro z hz
    simp [Config.insertArm,State.join,State.install,State.pivot,hz]
  · intro z hz
    rw [value,held z (by simp [w,State.pivot,hz])]
    exact project_keep new.splice hz
  · intro z fresh lab
    by_cases eq : z = d.tip
    · subst z
      rw [value,held d.tip (by simp [w,State.pivot]),project_tip new.splice,
        Plan.command,Plan.tip,joinPlan,ite_eq_left rfl]
      exact Paths.Uses.copy (mem_labels.mpr new.splice.anchor)
    have old : w.labeled z = false := by simp [w,State.pivot,fresh,eq]
    have mem : z ∈ w.batch (config A s) f := by
      unfold w at old ⊢
      simpa [Config.insertArm,State.join,State.install,old] using lab
    have arr : arrivals t f z := ⟨(State.batch_mem.mp mem).1,fresh⟩
    have out := insertion_arrival scan found new arr
    have ne : num z ≠ num d.tip := fun h => eq (Names.injective h)
    rw [value,out,Plan.command,Plan.tip,joinPlan,ite_eq_right ne]
    exact Paths.Uses.upper lx ly (scan_parent scan found arr)

def mergePlan (A : PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (x y : Node n m) (f : Fork (Node n m)) :=
  if f.left = f.right then
    joinPlan x y (num ((config A s).reserve t.used ((config A s).base f.left))) (num f.left)
  else joinPlan x y 0 0

theorem Diagram.merge (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) :
    Diagram t ((config A s).merge t k x y) (mergePlan A s t x y f) := by
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  by_cases eq : f.left = f.right
  · obtain ⟨g,new⟩ := (scan.found bank found).2 eq
    rw [new.merge found,mergePlan,ite_eq_left eq]
    exact Diagram.insert scan found new
  simp only [Config.merge,found,mergePlan,ite_eq_right eq]
  exact Diagram.reuse scan found

/-- Every legal mutation has an old-name program for its new gates. -/
theorem of_mutation {w : State (Node n m) Bit}
    (step : (config A s).model.Mutation (config A s).ChartSource t k w) :
    ∃ d, Diagram t w d := by
  have bank : (config A s).Bank := Reverse.setup_bank (Nat.le_add_right _ _)
  have cur := step.ready.good
  have core := bank.beforeChart.core _ cur
  have space := bank.beforeChart.space _ cur
  have loc := bank.beforeChart.table _ ⟨cur,cur.2.2.1.tracked.table⟩
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact ⟨_,Diagram.discover (Physical.Discovery.of_scan core space slot inp un edge) loc _⟩
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,_⟩ := (bank.beforeChart.shape scan kh hh hi hj high low edge sep same).found
    exact ⟨_,Diagram.merge ⟨h,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ found⟩

end GMP.Search.Routes

