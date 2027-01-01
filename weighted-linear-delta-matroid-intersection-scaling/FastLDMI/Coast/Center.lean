import FastLDMI.Coast.Open

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


open Star

/-- The part containing the designated hub after the first scan. -/
structure Center (h : V → V) (B : Matrix V V K) (A : Site V K)
    (p : V) (X : Site V K) (L : List (Site V K)) (t : Finset V) : Prop where
  trek : Trek h B A.zone (unitVec K p) (L ++ [X]) t
  march : Journey h B A.zone L (t ∪ X.zone)
  key : X.pivot = p
  normal : ∀ i ∈ X.zone, X.normal i = unitVec K p i
  quiet : ∀ i ∈ X.zone, B p i = 0
  cut : Cross B t X.zone (B p) (-unitVec K p)

theorem center (z : MapOK h B A.zone (unitVec K p) (L ++ [X]) t) (m : X.pivot = p) :
    Center h B A p X L t := by
  have w := z.trek
  obtain ⟨u,l,r⟩ := w.split
  obtain ⟨v,b,_,rfl,c,y⟩ := r.step
  obtain rfl := y.march.last
  obtain ⟨_,_,_,d,o⟩ := z
  obtain ⟨j,n,rfl⟩ := (o.cover X).mp (by simp)
  have t₀ := m ▸ b.mem
  rw [union_comm] at l
  refine ⟨w,l,m,fun _ => d.normal n t₀,fun _ => d.quiet n t₀,c.disjoint.symm,?_⟩
  intro i k j u
  by_cases a : j = p
  · rw [a,d.calm.alt.skew];simp
  rw [d.to_dark n t₀ (o.march.sub k) (o.rest _ k) u a]
  simp [Ne.symm a]

theorem choose (z : MapOK h B A.zone (unitVec K p) P t) (w : Gale.Paired h A.zone)
    (m : p ∈ A.zone) :
    ∃ L X, P = L ++ [X] ∧ Center h B A p X L t := by
  obtain ⟨L,X,rfl,k⟩ := z.trek.endOf w ⟨_,m,by simp⟩
  have x : X.pivot = p := by
    by_contra e
    simp [Ne.symm e] at k
  exact ⟨_,_,rfl,center z x⟩

namespace Center
variable (z : Center h B A p X L t)
include z

theorem bright : Bright h B X := (z.trek.march.member (by simp)).1

theorem mem : p ∈ X.zone := z.key ▸ z.bright.mem

theorem sub : X.zone ⊆ A.zone := subset_union_right.trans z.march.sub

theorem calm : Calm h B X.zone := z.trek.calm.restrict z.sub z.bright.whole

theorem clean (q₀ : Mirror h q (A.zone \ X.zone)) : Clean q B t := by
  have m := q₀.sub (t := t) fun _ n => mem_sdiff.mpr
    ⟨z.trek.march.sub n,disjoint_left.mp z.cut.disjoint n⟩
  exact m.clean (z.trek.calm.restrict z.trek.march.sub (z.trek.march.whole z.trek.calm.whole))

theorem beginRoute (a : Bright h B A) (w : Gale.Paired h A.zone)
    (m : Mirror h q (A.zone \ X.zone)) : Route h q B A L (t ∪ X.zone) := by
  let l : Lane h q B A.zone L (t ∪ X.zone) :=
    ⟨z.march,m.sub (sdiff_subset_sdiff Subset.rfl subset_union_right)⟩
  apply (init m.pair A B h).extend l _ z.trek.calm a
  apply first z.trek w
  intro Y n
  obtain ⟨v,_,d⟩ := z.march.member n
  have e : p ≠ Y.pivot := fun o => disjoint_left.mp d v.mem
    (mem_union_right _ (o ▸ z.mem))
  simp [e]

end Center


end
end FastLDMI.Coast
