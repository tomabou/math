import FastLDMI.Coast.Mirror

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


structure Lane (h q : V → V) (B : Matrix V V K) (s : Finset V)
    (P : List (Site V K)) (t : Finset V) : Prop where
  journey : Journey h B s P t
  mirror : Mirror h q (s \ t)

namespace Lane
variable (l : Lane h q B s P t)
include l

theorem sub : t ⊆ s := l.journey.sub

theorem member (m : X ∈ P) : Mirror h q X.zone := by
  obtain ⟨_,x,d⟩ := l.journey.member m
  exact l.mirror.sub (fun _ n => mem_sdiff.mpr ⟨x n,disjoint_left.mp d n⟩)

theorem march : March q B s P t := by
  induction P generalizing s with
  | nil => rw [l.journey.last]; exact .nil _
  | cons X P ih =>
    obtain ⟨u,m,rfl,c,y⟩ := l.journey.step
    exact .cons (((l.member (.head _)).bright Subset.rfl).mp m) rfl c
      (ih ⟨y,l.mirror.sub (sdiff_subset_sdiff subset_union_right Subset.rfl)⟩)

theorem trim (y : u ⊆ t) : March q B (s \ u) P (t \ u) := by
  induction P generalizing s with
  | nil => rw [l.journey.last];exact .nil _
  | cons X P ih =>
    obtain ⟨v,m,rfl,c,k⟩ := l.journey.step
    have d := c.disjoint.mono_right (y.trans k.sub)
    have e : (X.zone ∪ v) \ u = X.zone ∪ (v \ u) := by
      rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint d]
    exact .cons (((l.member (.head _)).bright Subset.rfl).mp m) e
      (c.restrict Subset.rfl sdiff_subset)
      (ih ⟨k,l.mirror.sub (sdiff_subset_sdiff subset_union_right Subset.rfl)⟩)

theorem clean (c : Calm h B s) : Clean q B (s \ t) :=
  l.mirror.clean (c.restrict sdiff_subset (c.whole.diff (l.journey.whole c.whole)))

theorem clean_site (c : Calm h B s) (m : X ∈ P) : Clean q B X.zone :=
  (l.member m).clean (c.restrict (l.journey.member m).2.1 (l.journey.member m).1.whole)

theorem join (b : Lane h q B t R u) : Lane h q B s (P ++ R) u := by
  have y (i) (n : i ∈ s \ u) : i ∈ s \ t ∨ i ∈ t \ u := by
    obtain ⟨m,z⟩ := mem_sdiff.mp n
    by_cases a : i ∈ t
    · exact .inr (mem_sdiff.mpr ⟨a,z⟩)
    exact .inl (mem_sdiff.mpr ⟨m,a⟩)
  exact ⟨l.journey.join b.journey,l.mirror.pair,
    fun i n => (y i n).elim (l.mirror.same i) (b.mirror.same i),
    fun i n => (y i n).elim (l.mirror.fiber i) (b.mirror.fiber i)⟩

omit l
theorem split (l : Lane h q B s (P ++ R) t) :
    ∃ u, Lane h q B s P u ∧ Lane h q B u R t := by
  obtain ⟨_,a,b⟩ := l.journey.split
  exact ⟨_,⟨a,l.mirror.sub (sdiff_subset_sdiff Subset.rfl b.sub)⟩,
    b,l.mirror.sub (sdiff_subset_sdiff a.sub Subset.rfl)⟩

end Lane

theorem of_march (v : March q B s P t) (m : Mirror h q s) :
    Lane h q B s P t := by
  refine ⟨?_,m.sub sdiff_subset⟩
  induction v with
  | nil => exact .nil _
  | cons a e c l ih =>
    subst_vars
    exact .cons ((m.bright subset_union_left).mpr a) rfl c (ih (m.sub subset_union_right))


end
end FastLDMI.Coast
