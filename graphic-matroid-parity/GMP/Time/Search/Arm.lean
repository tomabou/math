import GMP.Time.Search.Chart
import UMP.HITwoMerge

/-!
# Actual Join operations on physical codes

At a fresh ordinary insertion the second candidate is exactly the
recorded low arm head. Pending status follows from the old ordered
tree. Membership in the new batch follows from the actual fork and
splice. An inheritance step changes no codes.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {s : State V Bit}
  {x y z g : V} {k : ℕ} {M : V → V → Bit} {p : V → Code V} {f : Fork V}

theorem reuse (a : Chart c M s p) (k : ℕ) (x y : V) (f : Fork V) :
    Advances c M s (c.reuse s k x y f) p p := by
  refine a.static (t := c.reuse s k x y f) rfl ?_ (fun _ e => e)
    (fun _ e => .inl e) ?_
  · intro u v e
    exact State.preserved _ _ _ _ _ e (f.whole s e)
  · intro u lu
    simp [Config.reuse,State.join,State.install,lu]

theorem arm (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f g) :
    Insertion c s (c.insertArm s k x y f (c.step s f g)) (c.step s f g) (f.low.head?.getD g) := by
  let d := c.step s f g
  have core := bank.beforeChart.core _ scan.step.ready.good
  have space := bank.beforeChart.space _ scan.step.ready.good
  have route := (scan.found bank found).1
  have ok := m.valid core space
  have w : Whole d s.block := core.whole space (fun _ _ => f.whole s)
  refine ⟨ok,scan.two bank found m.same m.first,w,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v e
    exact State.preserved _ _ _ _ _ e (w u v e)
  · intro u v hu hv
    exact State.joined _ _ _ _ _ hu hv
  · intro u ku
    simp [Config.insertArm,State.join,State.install,State.pivot,ku]
  · intro u hu ku
    left
    simpa [Config.insertArm,State.join,State.install,State.pivot,hu.1,hu.2] using ku
  · intro u hu
    change (s.known u || u == d.bud || u == d.tip) = true
    by_cases b : u = d.bud
    · simp [b]
    by_cases t : u = d.tip
    · simp [t]
    have old : (c.step s f g).old u := ⟨b,t⟩
    rw [Config.make_old old] at hu
    simp [route.known u hu]
  · intro u lu
    simp [Config.insertArm,State.join,State.install,State.pivot,lu]
  · exact fun _ lu => space.old (.inl lu)
  · simp [Config.insertArm,State.join,State.install,State.pivot]
  · intro u hu touch
    have old := ok.old_of_adj touch
    have pending : s.labeled u = false :=
      Bool.eq_false_iff.mpr (core.ord.child m.branch old hu touch).2.2
    rw [Config.make_old old] at hu
    have onArm := m.entry u hu pending
    have inBatch : u ∈ (s.pivot d).batch c f :=
      State.batch_mem.mpr ⟨onArm,by simp [State.pivot,pending,show u ≠ d.tip from old.2]⟩
    exact ⟨pending,(State.install_new (c := c) (paths := (s.pivot d).armsPath f x y) (ret := some (d.g,d.bud)) inBatch).2.1⟩

/-- Record only the step and the other entrance. -/
def mergeCode (c : Config V) (s : State V Bit) (M : V → V → Bit) (p : V → Code V)
    (x y : V) : V → Code V :=
  match s.fork x y with
  | none => p
  | some f =>
    if f.left = f.right then
      match f.high.head? with
      | none => p
      | some g => patch (c.step s f g) M p (f.low.head?.getD g)
    else p

theorem merge_advance (bank : c.Bank) (scan : c.MergeScan s k x y)
    (a : Chart c M s p) :
    Advances c M s (c.merge s k x y) p (mergeCode c s M p x y) := by
  unfold Config.merge mergeCode
  cases found : s.fork x y with
  | none => exact ⟨a,fun _ _ => rfl,fun _ e => e⟩
  | some f =>
    by_cases e : f.left = f.right
    · obtain ⟨g,m⟩ := (scan.found bank found).2 e
      simp only [ite_eq_left e,m.first]
      exact (arm bank scan found m).advance a
    · simp only [ite_eq_right e]
      exact reuse a k x y f

end GMP.Search.Physical

