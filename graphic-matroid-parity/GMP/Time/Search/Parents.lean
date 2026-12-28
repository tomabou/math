import GMP.Time.Search.Gather
import UMP.HISlotSteps

/-!
# Predecessor comparisons use active slots only

Every still pending name has a predecessor in an actual VL bucket.
The possible new pending bud gets the old predecessor of the retiring
entrance. In particular no position needs to be inserted into a
timestamp table when a tip is installed in the conceptual order.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {x y g z v u : V} {f : Fork V} {k i j : ℕ}

def Visible (s : State V Bit) := ∀ z, Config.Pending s z → s.Listed (s.parent z)

namespace Visible

theorem discover (h : Visible s) (slot : s.vl.read k i = some u) (y : V) (flag : Bool) :
    Visible (c.discover s k u y flag) := by
  have seen : s.Listed u := ⟨k,VL.member slot⟩
  intro z hz
  cases flag
  · have a : (s.known z || c.pair y z) = true := hz.1
    have l : (s.labeled z || z == c.mate y || (z == y && false)) = false := hz.2
    change State.Listed _ (if c.pair y z then u else s.parent z)
    split
    · exact State.Listed.push rfl seen
    · next miss =>
      have pending : Config.Pending s z :=
        ⟨(Bool.or_eq_true_iff.mp a).resolve_right miss,by simp at l; exact l.1⟩
      exact State.Listed.push rfl (h z pending)
  let d := c.make s u y (c.pair y)
  have b : (s.known z || c.pair y z || z == d.bud || z == d.tip) = true := hz.1
  have l : (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = false := hz.2
  change State.Listed _ ((c.prepare s u y).redirect d z)
  by_cases bud : z = d.bud
  · rw [State.redirect,ite_eq_left (Or.inl bud)]
    exact State.Listed.push rfl seen
  simp at l
  obtain ⟨⟨⟨off,tip⟩,mate⟩,ne⟩ := l
  have pair : c.pair y z = false := by simp [Config.pair,ne,mate]
  have outside : d.inside z = false := by
    change (c.pair y z || z == d.bud || z == d.tip) = false
    simp [pair,bud,tip]
  have prior : s.known z = true := by simpa [pair,bud,tip] using b
  have pred : (c.prepare s u y).redirect d z = s.parent z := by
    simp [State.redirect,Config.prepare,outside,pair,bud,tip]
  rw [pred]
  exact State.Listed.push rfl (h z ⟨prior,off⟩)

theorem reuse (h : Visible s) (x y : V) (f : Fork V) (k : ℕ) :
    Visible (c.reuse s k x y f) := by
  intro z hz
  have lab : (s.labeled z || (s.batch c f).contains z) = false := hz.2
  exact State.Listed.push rfl (h z ⟨hz.1,(Bool.or_eq_false_iff.mp lab).1⟩)

theorem insert (h : Visible s) (bank : c.Bank) (scan : c.MergeScan s k x y)
    (_found : s.fork x y = some f) (m : c.NewArm s f g) :
    Visible (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  have core := bank.beforeChart.core _ scan.step.ready.good
  have space := bank.beforeChart.space _ scan.step.ready.good
  have ok := m.valid core space
  have gone : Config.Pending s g :=
    ⟨(m.branch.ancestor _ ok.old_g ok.gone).1,
      Bool.eq_false_iff.mpr (core.ord.child m.branch ok.old_g ok.gone ok.arc.symm).2.2⟩
  have anchor : s.Listed d.c := by
    have p : s.parent g = d.c := (core.ord.child m.branch ok.old_g ok.gone ok.arc.symm).1
    exact p ▸ h g gone
  intro z hz
  have on : (s.known z || z == d.bud || z == d.tip) = true := hz.1
  have off : (s.labeled z || z == d.tip || (w.batch c f).contains z) = false := hz.2
  change State.Listed _ (s.redirect d z)
  by_cases bud : z = d.bud
  · rw [State.redirect,ite_eq_left (Or.inl bud)]
    exact State.Listed.push rfl anchor
  simp at off
  obtain ⟨⟨un,tip⟩,absent⟩ := off
  have known : s.known z = true := by simpa [bud,tip] using on
  have outside : d.inside z = false := by
    apply Bool.eq_false_iff.mpr
    intro inside
    have a : f.inside s z = true := by
      change (f.inside s z || z == d.bud || z == d.tip) = true at inside
      simpa [bud,tip] using inside
    exact absent (State.batch_mem.mpr ⟨m.entry _ a un,by simp [w,State.pivot,un,tip]⟩)
  rw [show s.redirect d z = s.parent z by simp [State.redirect,bud,tip,outside]]
  exact State.Listed.push rfl (h z ⟨known,un⟩)

theorem mutation (h : Visible s) (bank : c.Bank)
    (step : c.model.Mutation c.ChartSource s k t) : Visible t := by
  cases step with
  | grow _ _ _ slot _ _ _ => exact h.discover slot _ _
  | @blossom b i j x y cur kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,_,branch⟩ := (bank.beforeChart.shape cur kh hh hi hj high low edge sep same).found
    change Visible (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact h.insert bank ⟨b,i,j,cur,kh,hh,hi,hj,high,low,edge,sep,same⟩ found m
    rw [Config.reuse_eq eq found]
    exact h.reuse _ _ _ _

theorem history {A : V → V → Bit} (bank : c.Bank) (nd : c.roots.Nodup)
    (h : c.Changes c.ChartSource (c.start A) k s) : Visible s ∧ Config.SlotOrder s := by
  induction h with
  | refl => exact ⟨fun _ hz => Bool.noConfusion hz.1,Config.SlotOrder.start nd A⟩
  | next _ step ih =>
    have ready := step.ready.good
    exact ⟨ih.1.mutation bank step,
      bank.beforeChart.slotOrder step ready.2.2.1 ready.1.1.places ih.2⟩

end Visible
end GMP.Search.Climb
