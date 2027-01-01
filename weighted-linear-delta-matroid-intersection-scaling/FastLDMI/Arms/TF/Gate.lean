import FastLDMI.Arms.TF.Expand

/-! # An opened block with no feasible selection at any later block -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

open Portal

structure Gate (h : V → V) (B : Matrix V V K) (A : Site V K) (g : V → K)
    (v : I → V → K) (d : I → Finset V) (P : List (Band I V K))
    (X : Band I V K) (u : Finset V) (C : Board I K) : Prop where
  clean : Clean h B A.zone
  march : March h B A.zone (sites P) (X.site.zone ∪ u)
  active : X.site.Active h B
  later : Later h B A g u
  wall : Wall ((start A.normal g).process h B (sites P)) [X.site]
  ready : Ready h B v d P
  inlet : Inlet h B v d X
  aligned : Aligned P
  screen : Screen B A.normal v (P ++ [X]) C
  upper : Ordered (cols C v g)

omit [Fintype I] in
theorem Grid.gate (w : Grid B A.normal v (P ++ X :: L) C)
    (p : Ready h B v d (P ++ X :: L)) (a : A.Active h B) (axis : Axis V)
    (m : Slice h B A.zone (sites (P ++ X :: L)))
    (j : March h B A.zone (sites P) (X.site.zone ∪ u))
    (l : Later h B A g u) : Gate h B A g v d P X u C := by
  have n : X ∈ P ++ X :: L := by simp
  have b : X.site.Active h B := (m.march.member (List.mem_map_of_mem n)).1
  have q := m.clean
  rw [sites,List.map_append,List.map_cons] at m
  have y := m.gap axis a
  refine ⟨q,j,b,l,y.wall q a j b l,fun _ e => p _ (List.mem_append_left _ e),
    p _ n,w.aligned.split.1,?_,w.upper _⟩
  have z := w.toScreen
  rw [← List.singleton_append,← List.append_assoc] at z
  exact z.front

def Pass (C : Board I K) (v : I → V → K) (g : V → K)
    (X : Band I V K) (i : I) (a : Finset I) :=
  Two (cols C v g) a (cols C v g X.cap) (cols C v g i)

def decode (d : I → Finset V) (a : Finset I) (i : I) :=
  gather d a ∪ d i

namespace Gate

theorem iff (k : Gate h B A g v d P X u C) (n : i ∈ X.via) :
    Pass C v g X i a ↔
    ∃ D, Virtual B v P a D ∧ value A.normal g D X.site.base (v i) ≠ 0 := by
  have l := k.screen.reflect (g := g) X.head
  rw [k.inlet.base] at l
  have r := k.screen.reflect (g := g) (Band.mem n)
  exact ⟨render k.upper k.screen.front k.aligned l r
    (k.screen.bound X.head) (k.screen.bound (Band.mem n)),
    fun ⟨_,h,e⟩ => h.two e k.upper k.screen.front k.aligned l r⟩

omit [Fintype I] in
theorem access (k : Gate h B A g v d P X u C) (e : Tape h B (sites P) q E)
    (t' : Packet h X.site.zone t) :
    Packet h A.zone (q ∪ t) ∧
    (KernelTest B (q ∪ t) A.normal g ↔ value A.normal g E X.site.base (echo B t X.site.normal) ≠ 0) := by
  obtain ⟨s,w⟩ := tape_part e k.march
  refine ⟨⟨union_subset (s.trans sdiff_subset)
    (t'.sub.trans (subset_union_left.trans k.march.sub)),w.join t'.whole,
    t'.nonempty.mono subset_union_right⟩,
    k.wall.open_echo k.active e k.march subset_union_left k.clean t'⟩

omit [Fintype I] in
theorem unpack (k : Gate h B A g v d P X u C) (s' : Packet h A.zone s)
    (hit : KernelTest B s A.normal g) (w : ¬Disjoint s X.site.zone) :
    ∃ q t E, Tape h B (sites P) q E ∧ Packet h X.site.zone t ∧
      s = q ∪ t ∧ value A.normal g E X.site.base (echo B t X.site.normal) ≠ 0 := by
  have n : Disjoint s u := by_contra fun r => k.later _ s' r hit
  have m : s \ X.site.zone ⊆ A.zone \ (X.site.zone ∪ u) := by
    intro i l
    obtain ⟨e,f⟩ := mem_sdiff.mp l
    exact mem_sdiff.mpr ⟨s'.sub e,fun z => (mem_union.mp z).elim f (disjoint_left.mp n e)⟩
  obtain ⟨D,e⟩ := Tape.covers k.march m (s'.whole.diff k.active.whole)
  have y : Packet h X.site.zone (s ∩ X.site.zone) := ⟨inter_subset_right,
    s'.whole.meet k.active.whole,not_disjoint_iff_nonempty_inter.mp w⟩
  exact ⟨_,_,D,e,y,(sdiff_union_inter _ _).symm,
    (k.access e y).2.mp (by rwa [sdiff_union_inter])⟩

end Gate
end FastLDMI.Arms.TF
