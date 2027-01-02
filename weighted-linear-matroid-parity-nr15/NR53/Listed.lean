import UMP.UnitHIArms
import NR53.HIDesk

/-! In each arm only the as yet unlabeled entrances must be listed.
Their names identify every block met by the arm. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

section

def entrances (s : UMP.HI.State V F) (p : List V) := p.filter fun z => !s.labeled z

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem in_entrances : z ∈ entrances s p ↔ z ∈ p ∧ s.labeled z = false := by
  simp [entrances]

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem arm_chain (a : Forest s) (d : ToJoint s u x p) :
    (u :: p).IsChain (Link s) := by
  obtain ⟨l,h⟩ := d.cut
  have e := (a.walks.path _ d.label).chain
  exact (List.isChain_split.mp (h ▸ e)).2

theorem arm_member (g : c.ChartSource s) (d : ToJoint s u x p) (h : z ∈ p) :
    s.block z ∈ entrances s p := by
  have a := arm_chain g.2.2.1 d
  have q := entered g.2.2.2 a h (d.away _ h)
  exact in_entrances.mpr ⟨(enter a h (d.away _ h)).1,
    g.2.2.2.name _ q (g.1.2.2.fixed _)⟩

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem tail_labeled (a : Forest s) (l : s.labeled x = true)
    (cut : s.path x = p ++ s.block x :: q) :
    ∀ z ∈ q, s.labeled z = true := by
  intro z hz
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hz
  let w := p ++ s.block x :: u
  have e : s.path x = w ++ z :: v := by simp [w,cut]
  have walk := a.walks.path _ l
  have nd := a.simple _ l
  rw [e] at walk nd
  have ne : z ≠ s.block x := by
    intro t
    exact (List.nodup_append.mp nd).2.2 (s.block x) (by simp [w]) _ List.mem_cons_self t.symm
  have mem : x ∈ z :: v := by
    obtain ⟨b,h⟩ := a.walks.ends _ l
    have last := congrArg List.getLast? (h.symm.trans e)
    rw [List.getLast?_append_of_ne_nil b (by simp),List.getLast?_append_of_ne_nil w
      (by simp),List.getLast?_singleton] at last
    exact List.mem_of_getLast? last.symm
  rcases List.mem_cons.mp mem with rfl|m
  · exact l
  have eq : s.block z = s.block x := by
    by_contra diff
    exact walk.noReturn nd m diff (by simp [w])
  exact Bool.eq_true_of_not_eq_false fun h =>
    ne ((a.tracked.names.waiting _ h).symm.trans eq)

end

/-! Moving one level up the forest removes precisely the last pending
entrance. It skips a suffix of arbitrary length inside the old block. -/
section

theorem arm_pop (bank : c.Bank) (ok : c.ChartSource s)
    (a : ToJoint s u x p) (hx : x ∈ p) :
    ∃ q, ToJoint s u (jump s x) q ∧ q ⊆ p ∧
      entrances s p = entrances s q ++ [s.block x] := by
  obtain ⟨_,_,q,hq,sub,_⟩ := a.climb hx bank ok
  obtain ⟨b,eb⟩ := a.cut
  obtain ⟨l,el⟩ := hq.cut
  have forest := ok.2.2.1
  have m := in_entrances.mp (arm_member ok a hx)
  have known := entered ok.2.2.2 (arm_chain forest a) hx (a.away _ hx)
  obtain ⟨w,ew⟩ := ok.1.1.entry.path x a.label (s.block x) ⟨known,m.2⟩
    (by rw [eb];simp [m.1])
  have eq : s.path x = l ++ u :: (q ++ s.block x :: w) := by
    change s.path x = s.path (jump s x) ++ _ at ew
    rw [ew,el,List.append_assoc,List.cons_append]
  have nd := forest.simple _ a.label
  have p1 : suffix (s.path x) u = p := by rw [eb] at nd ⊢;exact suffix_of_simple nd
  have p2 : suffix (s.path x) u = q ++ s.block x :: w := by
    rw [eq] at nd ⊢;exact suffix_of_simple nd
  have nil : entrances s w = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y h
    obtain ⟨n,e⟩ := in_entrances.mp h
    exact Bool.noConfusion (e.symm.trans (tail_labeled forest a.label ew y n))
  refine ⟨q,hq,sub,?_⟩
  rw [p1.symm.trans p2]
  unfold entrances at *
  rw [List.filter_append]
  simp [m.2,nil]

omit [Field F] [Fintype V] [DecidableEq F] in
theorem fork_ends (forest : Forest s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (hit : s.fork x y = some f) :
    ToJoint s f.left x f.high ∧ ToJoint s f.right y f.low ∧ f.arms.Nodup := by
  have px := forest.simple _ lx
  have py := forest.simple _ ly
  obtain ⟨same,⟨a,p,ep,_⟩,⟨b,q,eq,_⟩,hi,lo⟩ := s.fork_spec hit
  have hp : f.high = p := by rw [ep] at px hi;exact hi.trans (suffix_of_simple px)
  have hq : f.low = q := by rw [eq] at py lo;exact lo.trans (suffix_of_simple py)
  refine ⟨⟨lx,⟨a,by rw [hp,ep]⟩,
    fun z hz he => fork_misses hit px py he.symm (List.mem_append_left _ hz)⟩,
    ⟨ly,⟨b,by rw [hq,eq]⟩,
    fun z hz he => fork_misses hit px py (same.trans he).symm (List.mem_append_right _ hz)⟩,?_⟩
  have dis := (forest.fork_sides lx ly hit).1
  rw [ep] at px
  rw [eq] at py
  rw [UMP.HI.Fork.arms,List.nodup_append]
  refine ⟨hp.symm ▸ (List.nodup_cons.mp (List.nodup_append.mp px).2.1).2,
    hq.symm ▸ (List.nodup_cons.mp (List.nodup_append.mp py).2.1).2,?_⟩
  intro u hu v hv e
  exact dis _ hu v (by rw [eq,← hq];simp [hv]) (congrArg s.block e)

end

/-! No sealed vertex is needed as the parent of an entrance. The
slots already written by the scan suffice for all rank comparisons. -/
theorem listed_parent (ok : c.ChartSource s) (a : s.Available) (pend : Pending s z) :
    s.Listed (s.parent z) := by
  have l := ok.1.1.places.parent _ pend.1
  apply (a _ l).resolve_right
  intro h
  have walk := ok.2.2.1.walks
  have m := ((walk.path _ l).closed (walk.last l)).1
  rw [h z (ok.1.1.entry.edge z pend).symm,ok.2.2.1.tracked.names.waiting _ pend.2] at m
  obtain ⟨b,e⟩ := ok.1.1.entry.path _ l z pend m
  have len := congrArg List.length e
  simp at len

theorem listed_jump (ok : c.ChartSource s) (a : s.Available) (h : s.Listed x) :
    s.Listed (jump s x) := by
  unfold jump
  cases e : s.known (s.block x) with
  | true => exact listed_parent ok a ⟨e,ok.2.2.2.name _ e (ok.1.2.2.fixed _)⟩
  | false =>
    have eq := ok.1.1.single _ e x (ok.1.2.2.fixed x).symm
    rw [ok.2.2.2.root _ e,← eq]
    exact h

theorem listed_label (ok : c.ChartSource s) (m : s.Listed x) :
    s.labeled x = true ∧ x ∈ s.vl.bucket (c.height s x) := by
  obtain ⟨i,h⟩ := m
  have z := ok.1.1.places.slots i _ h
  exact ⟨z.1,z.2.symm ▸ h⟩

end NR53.Ordinary.HI
