import FastLDMI.Ford.Step

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ford
open Arms Polar Gale Coast Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H u v a b w δ : Finset V}
    {f g x y : V → K} {A X Y : Site V K} {p i j : V} {l : List V}
    {L P R : List (Site V K)}

variable {r : Step h B s f A t}


def Finish (h : V → V) (B : Matrix V V K) (t : Finset V) (f : V → K)
    (A : Site V K) (v : Finset V) :=
  (v = ∅ ∧ f A.pivot ≠ 0) ∨ Hit h B t f (B A.pivot) v

namespace Step
include r

theorem expand (k : u ⊆ s) : u ∩ A.zone ∪ u ∩ t = u := by
  rw [←inter_union_distrib_left,←r.union,inter_eq_left.mpr k]

theorem cut (k : Hit h B s f g u) :
    Hit h B t f g u ∨
      Won h B A g (u ∩ A.zone) ∧ Finish h B t f A (u ∩ t) := by
  have e := r.expand k.1.sub
  by_cases n : (u ∩ A.zone).Nonempty
  · have m : Coast.Real h A.zone (u ∩ A.zone) :=
      ⟨inter_subset_right,k.1.legal.meet r.left.fix r.here.whole,n⟩
    by_cases b : (u ∩ t).Nonempty
    · have v : Coast.Real h t (u ∩ t) :=
        ⟨inter_subset_right,k.1.legal.meet r.right.fix r.right.whole,b⟩
      obtain ⟨x,y⟩ := (r.both m v).mp (by rw [e];exact k.2)
      exact .inr ⟨⟨m,x⟩,.inr ⟨v,y⟩⟩
    have h := not_nonempty_iff_eq_empty.mp b
    rw [h,union_empty] at e
    obtain ⟨w,y⟩ := (r.direct (g:=g) m).mp (by rw [e];exact k.2)
    exact .inr ⟨⟨m,y⟩,.inl ⟨h,w⟩⟩
  rw [not_nonempty_iff_eq_empty.mp n,empty_union] at e
  exact .inl ⟨⟨inter_eq_left.mp e,k.1.legal,k.1.nonempty⟩,k.2⟩

theorem join (a : Won h B A g u) (b : Finish h B t f A v) :
    Hit h B s f g (u ∪ v) := by
  rcases b with ⟨rfl,m⟩|b
  · rw [union_empty]
    exact Hit.lift ⟨a.1,(r.direct a.1).mpr ⟨m,a.2⟩⟩ r.head
  refine ⟨⟨union_subset (a.1.sub.trans r.head) (b.1.sub.trans r.tail),
    a.1.legal.join b.1.legal ?_,a.1.nonempty.mono subset_union_left⟩,
    (r.both a.1 b.1).mpr ⟨a.2,b.2⟩⟩
  intro i w j d y
  exact disjoint_left.mp r.split.disjoint (r.here.whole i (a.1.sub w) j y.symm) (b.1.sub d)

theorem skip (b : ¬sees h B A.zone A.normal g) (k : Hit h B s f g u) :
    Hit h B t f g u := by
  rcases r.cut k with f|⟨⟨m,n⟩,_⟩
  · exact f
  exact (b ⟨_,m.sub,m.legal,n⟩).elim
end Step


end
end FastLDMI.Ford
