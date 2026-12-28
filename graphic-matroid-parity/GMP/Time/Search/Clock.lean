import GMP.Time.Search.Parents

/-!
# Exact predecessor ranks from pairs of indices

The numerical keys are precisely the two coordinates of the active
slots. They need no comparison of vectors, nor any encoded rank.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic Names Ordered.Input Blend

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s : UMP.HI.State V Bit} {x y : V} {k i j p q : ℕ}

theorem le_slot (ready : c.ChartSource s) (order : Config.SlotOrder s)
    (a : s.vl.read p i = some x) (b : s.vl.read p j = some y) :
    i ≤ j ↔ s.pos x ≤ s.pos y := by
  refine ⟨order.le a b,?_⟩
  intro le
  by_contra! lt
  have e := le_antisymm le (order.le b a lt.le)
  have places := ready.1.1.places
  have same := places.pos _ _ (places.slots _ _ (VL.member a)).1
    (places.slots _ _ (VL.member b)).1 e
  subst y
  exact lt.ne (ready.1.1.good.injective b a).2

theorem le_rank (ready : c.ChartSource s) (order : Config.SlotOrder s)
    (a : s.vl.read p i = some x) (b : s.vl.read q j = some y) :
    notLater (p,i) (q,j) ↔ c.rank s x ≤ c.rank s y := by
  have places := ready.1.1.places
  have bound := ready.2.2.1.tracked.table.budget
  obtain ⟨lx,hx⟩ := places.slots _ _ (VL.member a)
  obtain ⟨ly,hy⟩ := places.slots _ _ (VL.member b)
  rw [Config.rank_le (bound _ lx).le (bound _ ly).le,hx,hy]
  by_cases e : p = q
  · rw [← e] at b ⊢; simp [notLater,le_slot ready order a b]
  simp [notLater,e]

variable {n m : ℕ} {s : UMP.HI.State (Node n m) Bit} {c : Config (Node n m)} {t : Stamps}

def Located (t : Stamps) (v : VL (Node n m)) :=
  ∀ ⦃p i x⦄, v.read p i = some x → stamp t (num x) = (p,i)

theorem Located.ranks (loc : Located t s.vl) (ready : c.ChartSource s)
    (visible : Visible s) (order : Config.SlotOrder s) : Ranks t c s := by
  constructor
  intro u hu v hv
  obtain ⟨p,a⟩ := visible u hu
  obtain ⟨q,b⟩ := visible v hv
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp a
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp b
  rw [loc (p := p) (i := i) hi,loc (p := q) (i := j) hj]
  exact le_rank ready order hi hj

theorem Located.gather {M : Node n m → Node n m → Bit} {x y : Node n m} {k l : ℕ}
    {a : Found} {f : Fork (Node n m)} {q : Guide}
    (loc : Located t s.vl) (bank : c.Bank) (nd : c.roots.Nodup)
    (history : c.Changes c.ChartSource (c.start M) l s)
    (scan : c.MergeScan s k x y) (found : s.fork x y = some f)
    (h : q.Models s) (data : a.Matches q s f) :
    (Climb.gather (a,t)).1 = ((a,t),(((stage c s f).batch c f).map num).toArray) ∧
    (Climb.gather (a,t)).2 ≤ 8 + 36 * (steps s f.high + steps s f.low) := by
  obtain ⟨visible,order⟩ := Visible.history bank nd history
  exact gather_actual bank scan found (quiet history)
    (loc.ranks scan.step.ready.good visible order) h data

end GMP.Search.Climb
