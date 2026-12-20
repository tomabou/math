import LDMI.Tie
import LDMI.Sweep

/-! Construction of all masks of a merged menu. A lane gives an
orientation, with the terminal piece on the second arm. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V]
  {x y i j k h a b u v : V} {t : Wood V} {J L R P Q T : Finset V}
set_option linter.unusedSectionVars false

namespace Wood

def atNode (t : Wood V) (w : Sweep V) (P : Finset V) (i : V) :=
  w.pick (fun y => decide (y ∈ P ∧ t.own y = i)) i

theorem atNode_spec (w : Sweep V) (hi : i ∈ t.arc P) :
    t.atNode w P i ∈ P ∧ t.own (t.atNode w P i) = i := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp hi
  exact of_decide_eq_true (w.hit (p := fun y => decide (y ∈ P ∧ t.own y = i))
    i ⟨j,decide_eq_true ⟨hj,eq⟩⟩)

def frontPath (t : Wood V) (f : Frame V) (b u v k y : V) (T : Finset V) :=
  insert (f.mate b) (t.base (t.own k) ∪ t.span (t.upto (t.branch v u) y) k y T)

def backPath (t : Wood V) (f : Frame V) (b u v h y : V) (T : Finset V) :=
  T ∪ t.remainder f b (t.own h) (t.run (t.branch u v) h u)
    (t.run (t.fromAt (t.branch v u) y) y v)

def lanePath (t : Wood V) (w : Sweep V) (f : Frame V) (b u v h k x : V) :=
  let y := t.atNode w (t.branch v u) (t.own x)
  if x ∈ t.active then t.frontPath f b u v k y (t.last x)
  else t.backPath f b u v h y (t.takeIn (t.own x) x)

def merged (t : Wood V) (w : Sweep V) (f : Frame V) (b u v h k : V) : Menu V :=
  ⟨t.newKeys (t.both u v) (t.own h), t.extended (t.own h),fun x =>
    if t.own x ∈ t.arc (t.branch v u) then t.lanePath w f b u v h k x
    else t.lanePath w f b v u k h x⟩
end Wood

variable [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V}

structure Lane (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (J : Finset V) (a b u v h k : V) : Prop extends Gather I r z t J a b where
  fork : Fork t u v h k
  contact : Meet r t u v ∨ Meet r t v u
  left : t.arc (t.branch u v) ⊆ J
  right : t.arc (t.branch v u) ⊆ J
  root : a = t.own h ∨ a = t.own k

namespace Lane
variable (g : Lane I r z t J a b u v h k)
include g
local notation "H" => t.combine r z I.f J a b

theorem swap : Lane I r z t J a b v u k h :=
  ⟨g.toGather,g.fork.swap,g.contact.symm,g.right,g.left,g.root.symm⟩

theorem parent : t.up h = t.par a := by
  rcases g.root with e|e
  · rw [e]; rfl
  rw [e]; exact (g.fork.heads g.tree (g.sub (g.left (t.arc_mem g.fork.left.start)))).2.1

theorem front (hy : y ∈ t.branch v u) (T : Finset V) :
    Line t (t.own y) T (t.own k) (t.arc (t.upto (t.branch v u) y))
      (t.span (t.upto (t.branch v u) y) k y T) := (g.fork.right.front g.tree hy).line g.tree T

theorem front_sub : t.arc (t.upto (t.branch v u) y) ⊆ J :=
  (t.arc_sub (filter_subset ..)).trans g.right

theorem turn (hy : y ∈ t.branch v u)
    (free : t.own y = a → t.own y ∉ t.fwd) :
    Turn I r z t J a b u v (t.own h) (t.own y)
      (t.arc (t.branch u v)) (t.arc (t.fromAt (t.branch v u) y))
      (t.run (t.branch u v) h u) (t.run (t.fromAt (t.branch v u) y) y v) := by
  have l := g.fork.left.arm g.tree
  have q := (g.fork.right.back g.tree hy).arm g.tree
  have ap : Disjoint (t.arc (t.branch u v)) (t.arc (t.fromAt (t.branch v u) y)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,e⟩ := mem_image.mp hi
    obtain ⟨z0,hz,f⟩ := mem_image.mp hj
    obtain ⟨hz0,no⟩ := Wood.mem_fromAt.mp hz
    obtain ⟨hx0,eq⟩ := g.fork.overlap g.tree hx hz0 (e.trans f.symm)
    have yk : y = k := by
      by_contra n; exact no (by rw [eq]; exact g.fork.right.first g.tree hy n)
    subst y x z0
    have he := e.trans f.symm
    have hf := g.fork.shared_fwd g.tree he
    rw [he] at hf
    exact free (by rw [← he]; rcases g.root with m|m <;> grind) hf
  refine ⟨g.toGather,l,q,g.left,(t.arc_sub (filter_subset ..)).trans g.right,ap,g.parent,?_,
    g.fork.left.right,g.fork.right.right⟩
  rcases g.contact with c|c
  · exact c.two g.tree l q ap
  rw [union_comm]; exact c.two g.tree q l ap.symm

theorem route (w : Sweep V) (hx : x ∈ t.newKeys J a) (sel : t.own x ∈ t.arc (t.branch v u)) :
    Carries I.f (H).d b (t.lanePath w I.f b u v h k x) ∧
    Firm (H).d (H).A ((H).d.below b) (t.lanePath w I.f b u v h k x) x (t.allowed J a x) := by
  let y := t.atNode w (t.branch v u) (t.own x)
  obtain ⟨hy,eq⟩ : y ∈ t.branch v u ∧ t.own y = t.own x := Wood.atNode_spec w sel
  unfold Wood.lanePath; dsimp only
  by_cases act : x ∈ t.active
  · rw [if_pos act]
    have m : x ∈ t.bucket (t.own y) := by rw [eq]; exact g.tree.key act
    have l := g.front hy (t.takeOut (t.own y) x)
    have d := g.down_key l g.front_sub g.swap.parent m
    rw [eq] at d
    exact d
  rw [if_neg act]
  have ix := (g.inputs ((mem_union.mp (mem_erase.mp hx).2).resolve_left
    fun e => act (g.active e))).2
  have iy : x ∈ t.inlet (t.own y) := by rwa [eq]
  have n := (mem_erase.mp hx).1
  have ct := g.turn hy (by
    intro m e
    have no := (mem_sdiff.mp e).2
    have st := (g.tree.parent _ (mem_sdiff.mp e).1).entry
    rw [Wood.inlet_single no,mem_singleton] at iy st
    exact n (by rwa [← m,st]))
  have z0 := And.intro (ct.carries_route (g.tree.in_end iy)) (ct.in_key iy n)
  rw [eq] at z0
  exact z0

theorem fixed (hy : y ∈ t.branch v u) (c : Carries I.f r.d (t.own y) T)
    (p : Firm r.d r.A (z.labels r) T x {x}) :
    ∃ S, Carries I.f (H).d b S ∧ Firm (H).d (H).A ((H).d.below b) S x {x} := by
  by_cases n : t.own y ∈ t.rev
  · have ct := g.turn hy (fun _ f => (mem_sdiff.mp f).2 n)
    have o : InEnd I.f r.d t (t.own y) T := by rwa [InEnd,if_pos n]
    exact ⟨_,ct.carries_route o,ct.private_inlet o p⟩
  have hv : t.own y ∈ t.fwd := mem_sdiff.mpr ⟨g.sub (g.right (t.arc_mem hy)),n⟩
  have o : OutEnd I.f r.d t (t.own y) T := by rwa [OutEnd,if_pos hv]
  exact ⟨_,g.down_fixed (g.front hy T) g.front_sub g.swap.parent o p⟩

end Lane
end LDMI
