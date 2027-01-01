import FastLDMI.Arms.Split

/-! # Existence and soundness of a rank-one split tree

The tree stores a bit mask at each node. A non-leaf node has two
nonempty children. An empty input has just the empty leaf.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Scan

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}

theorem Clean.side (a : Clean h B s) (d : Axis V) (m : 2 < s.card) :
    ∃ t, Side h B s t := by
  classical
  obtain ⟨p,k⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨q,n,z⟩ := a.binary.mate p
  by_cases hit : ∃ j ∈ s \ {p,q}, B p j ≠ 0
  · let b := a.restrict sdiff_subset (a.whole.diff (a.binary.double n z))
    obtain ⟨R,_,_,_,_,_,w⟩ := ScanView.compute_part d b (B p)
    obtain ⟨i,v,l⟩ := Network.source w.toNetwork (w.touched hit)
    exact ⟨_,side_from a k n z w v l⟩
  push Not at hit
  exact ⟨_,side_isolated a k n z hit m⟩

theorem Clean.join (a : Clean h B s) (b : Clean h B t) (q : Cross B s t f g) :
    Clean h B (s ∪ t) := by
  refine ⟨a.binary,a.alt,a.whole.join b.whole,?_⟩
  intro u k w r
  have parts : u = (u ∩ s) ∪ (u ∩ t) := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr k]
  have l := w.meet a.whole
  have y := w.meet b.whole
  by_cases e : (u ∩ s).Nonempty
  · by_cases z : (u ∩ t).Nonempty
    · have p := q.restrict (u := u ∩ s) (v := u ∩ t) inter_subset_right inter_subset_right
      have m := p.broken (a.broken inter_subset_right l e)
        (b.broken inter_subset_right y z)
      exact (m.singular (by rwa [← parts])).elim
    rw [not_nonempty_iff_eq_empty.mp z,union_empty] at parts
    exact a.none u (inter_eq_left.mp parts.symm) w r
  rw [not_nonempty_iff_eq_empty.mp e,empty_union] at parts
  exact b.none u (inter_eq_left.mp parts.symm) w r

inductive RankTree (V : Type)
  | tip (s : Finset V)
  | fork (s : Finset V) (left right : RankTree V)

namespace RankTree

def set : RankTree V → Finset V
  | tip s => s
  | fork s _ _ => s

inductive Good (h : V → V) (B : Matrix V V K) : RankTree V → Prop
  | tip {s} : Clean h B s → s.card ≤ 2 → Good h B (.tip s)
  | fork {l r s f g} : Good h B l → Good h B r →
      l.set.Nonempty → r.set.Nonempty → s = l.set ∪ r.set →
      Cross B l.set r.set f g → Good h B (.fork s l r)

omit [DecidableEq V] [Fintype V] in
theorem set_tip (s : Finset V) : (tip s).set = s := rfl

theorem Good.clean {y : RankTree V} (a : y.Good h B) : Clean h B y.set := by
  induction a with
  | tip a _ => exact a
  | fork _ _ _ _ e c l r => rw [set,e];exact l.join r c

theorem exists_iff (d : Axis V) :
    (∃ r : RankTree V, r.set = s ∧ r.Good h B) ↔ Clean h B s := by
  refine ⟨?_,?_⟩
  · rintro ⟨r,rfl,a⟩; exact a.clean
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a
    by_cases m : s.card ≤ 2
    · exact ⟨_,rfl,Good.tip a m⟩
    obtain ⟨t,b,k,w,f,g,e⟩ := a.side d (lt_of_not_ge m)
    have l : s \ t ⊂ s := sdiff_ssubset b.1 k
    obtain ⟨u,x,y⟩ := ih t b (a.restrict b.1 w)
    obtain ⟨v,z,r⟩ := ih (s \ t) l (a.restrict l.1 (a.whole.diff w))
    refine ⟨.fork s u v,rfl,.fork y r (x.symm ▸ k) ?_ ?_ (f := f) (g := g) ?_⟩
    · rw [z];exact sdiff_nonempty.mpr b.2
    · rw [x,z,union_sdiff_of_subset b.1]
    rw [x,z];exact e

end RankTree
end FastLDMI.Arms
