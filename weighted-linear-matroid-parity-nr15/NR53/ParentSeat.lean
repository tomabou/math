import NR53.BucketKeep
import NR53.ArmHeads

/-! The high entrance may retire. The distinct low entrance remains
listed, so a scan on the long side always consumes short-side capacity. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

section

theorem grow_pays (ok : c.ChartSource s) (vir : c.Virgin s y)
    (side : c.base (c.mate y) = c.base y) (u : V) (k : ℕ) (b : Bool) :
    Pays c s (c.discover s k u y b) 1 (c.base y) := by
  have un := (vir.fresh (c.mate y) (.inr rfl)).2
  have old : ∀ i, s.labeled i = true → (c.discover s k u y b).labeled i = true := by
    intro i l
    cases b <;> simp [discover,lower,instant,UMP.HI.State.join,UMP.HI.State.pivot,UMP.HI.Config.prepare,l]
  have lab : (c.discover s k u y b).labeled (c.mate y) = true := by
    cases b <;> simp [discover,lower,instant,UMP.HI.State.join]
  have listed (i : V) : (c.discover s k u y b).Listed i ↔ s.Listed i ∨ i = c.mate y := by
    cases b <;> simp only [discover,Bool.false_eq_true,ite_false,ite_true,instant]
    · exact add_listed _ _ _ _ _ _
    · exact add_listed ((c.prepare s u y).pivot (c.make s u y (c.pair y))) c
        (s.path u ++ [_,_]) y (some _) i
  refine ⟨pay_list (List.nodup_singleton (c.mate y)) old ?_,
    fun i h => (listed i).mpr (.inl h),fun h =>
    ⟨c.mate y,side.trans h,new_label ok un,(listed _).mpr (.inr rfl)⟩⟩
  simpa only [List.mem_singleton,forall_eq] using And.intro un lab

omit [DecidableEq F] [Fintype V] in
theorem spare_off (r : c.Route s x y f) (sp : c.Space s) (i : V) (m : i ∈ f.arms) (b : Bool) :
    i ≠ c.reserve s.used b := by
  intro e
  have h := r.known _ (f.contains s m)
  rw [e,sp.free] at h
  contradiction

omit [DecidableEq F] [Fintype V] in
theorem pivot_ready (r : c.Route s x y f) (sp : c.Space s) (z : V) :
    entrances (s.pivot (c.step s f z)) f.arms = entrances s f.arms := by
  apply List.filter_congr
  intro i hi
  simp [UMP.HI.State.pivot,step,make,spare_off r sp i hi]

theorem earning (bank : c.Bank) (a : c.MergeScan s k x y)
    (found : s.fork x y = some f) :
    (entrances s f.arms).Nodup := by
  obtain ⟨lx,ly,_⟩ := a.contacts bank
  exact List.Nodup.filter _ (fork_ends a.step.ready.good.2.2.1 lx ly found).2.2

theorem reuse_pays (bank : c.Bank) (a : c.MergeScan s k x y)
    (found : s.fork x y = some f) : Pays c s (c.reuse s k x y f) (countIn s f) false := by
  let p := s.batch c f
  let w := s.armsPath f x y
  let t := s.install c p w none
  have old : ∀ z, s.labeled z = true → t.labeled z = true :=
    fun z l => (install_label (c := c) p w none).mpr (.inl l)
  refine ⟨pay_list (earning bank a found) old ?_,?_,by simp⟩
  · exact fun i hi => ⟨(in_entrances.mp hi).2,
      (install_label (c := c) p w none).mpr (.inr ((batch_in _ _ _ i).mpr hi))⟩
  · exact fun z hz => (install_listed (s := s) (c := c) p w none).mpr (.inl hz)

end

/-! Even when the high entrance retires, the second entrance occupies
a permanent slot. This pays for every change of a basic name. -/
theorem arm_pays (bank : c.Bank) (a : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z) (quiet : s.Quiet) :
    Pays c s (c.insertArm s k x y f (c.step s f z)) (countIn s f) (c.base z) := by
  have ok := a.step.ready.good
  have sp := bank.beforeChart.space s ok
  have r := (a.found bank found).1
  let d := c.step s f z
  let t := s.pivot d
  let p := t.batch c f
  let w := t.armsPath f x y
  let ret := some (d.g,d.bud)
  let out := t.install c p w ret
  have old : ∀ i, s.labeled i = true → out.labeled i = true := by
    intro i l
    apply (install_label (s := t) (c := c) p w ret).mpr
    left
    simp [t,UMP.HI.State.pivot,l]
  have batch (i) : i ∈ p ↔ i ∈ entrances s f.arms := by
    rw [show p = t.batch c f from rfl,batch_in]
    exact Iff.of_eq (congrArg (i ∈ ·) (pivot_ready r sp z))
  have list (i) : out.Listed i ↔ s.Listed i ∨ i ∈ p ∧ t.retired i = false :=
    install_listed (s := t) (c := c) p w ret
  refine ⟨pay_list (earning bank a found) old ?_,fun i l => (list i).mpr (.inl l),?_⟩
  · exact fun i hi => ⟨(in_entrances.mp hi).2,
      (install_label (s := t) (c := c) p w ret).mpr (.inr ((batch i).mpr hi))⟩
  · intro side
    obtain ⟨v,_,_,e,ne,h,_⟩ := both_heads bank a found m
    have ent := first_mem e
    have un := (in_entrances.mp ent).2
    have alive : s.retired v = false := Bool.eq_false_iff.mpr fun i =>
      Bool.noConfusion (un.symm.trans (quiet v i))
    have mm : v ∈ p := (batch v).mpr (by rw [arm_names];exact List.mem_append_right _ ent)
    have stay : t.retired v = false := by
      change (s.retired v || (v == z)) = false
      simp [alive,ne.symm]
    exact ⟨v,h.trans side,new_label ok un,(list v).mpr (.inr ⟨mm,stay⟩)⟩

/-! A new tip occupies the position immediately after its anchor.
Redirecting the pending children in the arms preserves all pairwise
comparisons of their parents, including equality. -/
section
variable {d : Step2 V}

def shifted (d : Step2 V) (x : V) := if x = d.c then d.tip else x

omit [Fintype V] [DecidableEq F] in
theorem shifted_height (u : c.Splice s d) (l : s.labeled x = true) :
    c.height (s.pivot d) (shifted d x) = c.height s x := by
  unfold shifted
  split
  next e => rw [e]; exact u.level_tip
  next => exact u.stable _ l

theorem shifted_pos (ok : c.ChartSource s) (u : c.Splice s d) (l : s.labeled x = true) :
    (s.pivot d).pos (shifted d x) = s.pos x + if s.pos d.c ≤ s.pos x then 1 else 0 := by
  by_cases e : x = d.c
  · simp [shifted,e,UMP.HI.State.pivot,UMP.HI.State.shift]
  have ne : s.pos x ≠ s.pos d.c := fun h => e (ok.1.1.places.pos _ _ l u.anchor h)
  simp only [shifted,ite_eq_right e,UMP.HI.State.pivot,UMP.HI.State.shift,
    ite_eq_right (u.fresh x l).2]
  split_ifs <;> omega

theorem shifted_le (ok : c.ChartSource s) (u : c.Splice s d)
    (a : s.labeled x = true) (b : s.labeled y = true) :
    c.rank (s.pivot d) (shifted d x) ≤ c.rank (s.pivot d) (shifted d y) ↔
      c.rank s x ≤ c.rank s y := by
  have lim : ∀ i, s.labeled i = true → (s.pivot d).pos (shifted d i) ≤ (s.pivot d).bound := by
    intro i l
    rw [shifted_pos ok u l]
    change _ ≤ s.bound+1
    have := u.budget i l
    split <;> omega
  rw [rank_le (lim x a) (lim y b),rank_le (u.budget _ a).le (u.budget _ b).le,
    shifted_height u a,shifted_height u b,shifted_pos ok u a,shifted_pos ok u b]
  split_ifs <;> omega

omit [Fintype V] [DecidableEq F] in
theorem parent_shift (r : c.Route s x y f) (sp : c.Space s) (z : V)
    (m : u ∈ f.arms) :
    (s.pivot (c.step s f z)).parent u = shifted (c.step s f z) (s.parent u) := by
  have off := spare_off r sp u m
  simp [UMP.HI.State.pivot,UMP.HI.State.redirect,step,make,off,f.contains s m,shifted]
  rfl

theorem parent_le (bank : c.Bank) (a : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z)
    (i : u ∈ f.arms) (j : v ∈ f.arms) :
    let t := s.pivot (c.step s f z)
    c.rank t (t.parent u) ≤ c.rank t (t.parent v) ↔
      c.rank s (s.parent u) ≤ c.rank s (s.parent v) := by
  have ok := a.step.ready.good
  have sp := bank.beforeChart.space s ok
  have r := (a.found bank found).1
  dsimp only
  rw [parent_shift r sp z i,parent_shift r sp z j]
  exact shifted_le ok m.splice
    (ok.1.1.places.parent _ (r.known _ (f.contains s i)))
    (ok.1.1.places.parent _ (r.known _ (f.contains s j)))

end

end NR53.Ordinary.HI
