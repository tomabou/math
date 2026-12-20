import LDMI.Return

/-! Locating holes along an inlet route. The induction only peels
steps with parent strictly earlier than the terminal parent. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {m : V → V}
  {J L R P Q S T X : Finset V}
set_option linter.unusedSectionVars false

namespace Gather
variable (w : Gather I r z t J a b)
include w
theorem may_hole (l : Line t u T h L P) (o : OutEnd I.f r.d t u T)
    (hk : k ∈ J) (hx : x ∈ t.inlet k) (hi : i ∈ P) (e : i ∈ t.allowed J a x) :
    t.own i ∈ L ∧ t.own i ≠ h ∧ ¬t.lt (t.par k) (t.par (t.own i)) := by
  have q := w.inlet hk hx
  refine ⟨w.tree.hull_own (l.nodes w.tree) (l.sub w.tree o hi),?_,?_⟩
  · intro he
    obtain ⟨g,n⟩ := w.inputs (w.input_only q e)
    rw [he] at g n
    have s := w.sub g
    exact disjoint_left.mp (w.tree.parts s) (w.tree.inlet s n)
      (l.head w.tree o hi (w.tree.inlet_in s n))
  have g := w.input_bound q e
  rwa [Wood.up,w.tree.own_inlet (w.sub hk) hx] at g

theorem after (l : Line t u T h L P) (o : OutEnd I.f r.d t u T)
    (hk : k ∈ J) (hx : x ∈ t.inlet k) (hh : h ∈ J)
    (eq : t.par h = t.par k) (hi : i ∈ P) : i ∉ t.allowed J a x := by
  intro e
  obtain ⟨g,n,b0⟩ := w.may_hole l o hk hx hi e
  exact b0 (by rw [← eq]; exact l.rise w.tree (w.sub hh) g n)

theorem peel_before (l : Line t u T h L P) (o : OutEnd I.f r.d t u T)
    (hk : k ∈ J) (hx : x ∈ t.inlet k)
    (nt : ∀ j ∈ L, j ≠ h → t.par j ≠ t.par k)
    (ap : Apart r.d (z.labels r) (t.hull r.d L) Q)
    (lv : Q ⊆ r.live I.f)
    (f : ∀ y ∈ t.active, t.lt y (t.par k) → Fenced r t y Q)
    (e : Accept r.d r.A (z.labels r) (P ∪ Q) (t.allowed J a x) m) :
    ports (P ∪ Q) m ⊆ Q := by
  induction l with
  | last h =>
    intro i hi
    refine (mem_union.mp (ports_subset hi)).resolve_left fun g => ?_
    obtain ⟨p,n,_⟩ := w.may_hole (.last h) o hk hx g (e.holes hi)
    exact n (mem_singleton.mp p)
  | @down h j L P s own fresh tail ih =>
    have l := Line.down s own fresh tail
    have pj := (w.tree.parent _ s).act
    have pk := (w.tree.parent _ (w.sub hk)).act
    have nj : j ≠ h := fun e => fresh (e ▸ tail.start)
    rcases w.tree.ord.trich _ pj _ pk (nt _ (mem_insert_of_mem tail.start) nj) with lt|gt
    · have q := tail.seal_more w.tree o s own fresh (L := t.allowed J a x) (by
        intro i hi he
        have node := w.tree.par_node s own
        have v := w.tree.out_sub node (w.tree.par_key s own) hi
        obtain ⟨g,n⟩ := w.inputs (w.input_only (w.inlet hk hx) he)
        rw [w.tree.owner node (t.exit_in _ _ v)] at g n
        exact False.elim (disjoint_left.mp (w.tree.parts (w.sub g)) (w.tree.inlet (w.sub g) n) v))
        ap lv (fun _ hy => f _ pj lt _ (w.tree.active (w.tree.par_node s own) hy))
      rw [union_assoc] at e ⊢
      rw [← q.ports_eq e]
      exact ih (fun i hi _ => nt _ (mem_insert_of_mem hi) (fun eq => fresh (eq ▸ hi)))
        (ap.left (t.hull_sub _ (subset_insert ..))) (q.rest e)
    intro i hi
    refine (mem_union.mp (ports_subset hi)).resolve_left fun g => ?_
    obtain ⟨p,n,b0⟩ := w.may_hole l o hk hx g (e.holes hi)
    have m0 := (mem_insert.mp p).resolve_left n
    apply b0
    by_cases he : t.own i = j
    · rwa [he]
    exact w.tree.ord.trans _ pk _ pj _ (w.tree.parent _ (tail.full s m0)).act gt
      (tail.rise w.tree s m0 he)

end Gather

namespace Turn
variable (c : Turn I r z t J a b u v h k L R P Q)
include c
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "tip" => I.f.mate b
local notation "D" => t.remainder I.f b h P Q

theorem untied (hj : j ∈ L) (n : j ≠ h) : t.par j ≠ t.par k := by
  intro eq
  have v := c.left.rise c.tree c.seenL hj n
  rw [c.start] at v
  have g := c.ties _ (c.subL hj) _ c.headR
    (fun u => disjoint_left.mp c.apart_nodes hj (u ▸ c.right.start)) eq
  rcases g with he|he
  · exact c.tree.ord.irrefl _ c.pa (by rwa [he] at v)
  exact c.tree.ord.irrefl _ c.pa (by rwa [eq,he] at v)

theorem base_other (o : InEnd I.f r.d t k T) :
    Apart r.d (z.labels r) (t.enter r.d h) (P ∪ (T ∪ Q)) :=
  (c.left_free.right subset_union_left).union
    ((c.pair.mono ((Wood.enter_in c.seenL _).trans (t.area_sub _ c.left.start)) (c.subK o)).union
      (c.left_free.right subset_union_right))

theorem later_ports (hx : x ∈ t.inlet k) (o : InEnd I.f r.d t k T)
    (lt : t.lt (t.par a) (t.par k))
    (e : Accept (H).d (H).A ((H).d.below b) (T ∪ D) (t.allowed J a x) m) :
    ports (T ∪ D) m ⊆ T := by
  have pq := c.subBoth
  have sk := c.subIn o
  have sub : P ∪ (T ∪ Q) ⊆ U := by grind
  have g := c.base_other o
  have sf := c.tip_seal c.headL c.start sub (g.left (c.tree.base_sub c.seenL)) g.disj
    (c.allow_tip x) (by
      intro i hi he
      by_cases n : i ∈ T
      · exact c.tree.early_no c.seenR c.pa (Wood.enter_in c.seenR _ (o.sub n)) he lt
      exact c.no_lines (by grind) he)
  rw [show T ∪ D = ({tip} ∪ t.base h) ∪ (P ∪ (T ∪ Q)) by unfold Wood.remainder; grind] at e ⊢
  rw [← sf.ports_eq e]
  have r0 := sf.rest e
  have u0 := union_subset (c.subK o) c.subQ
  have p := c.peel_before c.left (c.tree.end_out c.actL) c.headR hx (fun _ => c.untied)
    (c.pair.right u0) (u0.trans ((c.group_sub c.subR).trans c.ins.part_live))
    (fun _ hy e0 => (c.right.fence_hull c.tree c.seenR hy e0).sub u0)
    (m := m) ⟨c.old_legal sub r0.toLegal,r0.holes⟩
  intro i hi
  exact (mem_union.mp (p hi)).resolve_right fun g0 =>
    c.after c.right (c.tree.end_out c.actR) c.headR hx c.headR rfl g0 (r0.holes hi)

end Turn
end LDMI
