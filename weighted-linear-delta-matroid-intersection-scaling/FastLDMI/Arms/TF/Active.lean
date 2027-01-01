import FastLDMI.Arms.TF.Board

/-! # At least one ordinary row in every block -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable [DecidableEq K]

omit [Fintype I] [DecidableEq K] in
theorem Inlet.has (p : Inlet h B v d X) (a : X.site.Active h B)
    (k : Clean h B X.site.zone) : X.via.Nonempty := by
  have m := card_pos.mpr (show X.site.zone.Nonempty from ⟨_,a.mem⟩)
  have e := a.whole.even k.binary
  have z := p.dim
  exact card_pos.mp (by omega)

theorem Grid.lit (w : Grid B A.normal v L C) (p : Ready h B v d L)
    (m : Slice h B A.zone (sites L)) (k : A.Active h B) (z : 2 < A.zone.card)
    (n : X ∈ L) : ∃ i ∈ X.via, i ∈ lights C := by
  have q : X.site ∈ sites L := List.mem_map_of_mem n
  have c := m.march.clean_site m.clean q
  have u := m.small z q
  have r : X.site.zone ⊂ A.zone := ⟨(m.march.member q).2.1,
    fun b => by have := card_le_card b;omega⟩
  obtain ⟨P,R,e⟩ := List.append_of_mem n
  have b := m.march
  rw [e,sites,List.map_append,List.map_cons] at b
  obtain ⟨t,o,j⟩ := b.split
  obtain ⟨s,a,rfl,y,_⟩ := j.step
  rcases o.awake y a m.clean k r with h|⟨Y,f,h⟩
  · obtain ⟨i,u,l⟩ := (p _ n).reached c a h
    refine ⟨i,u,mem_filter.mpr ⟨mem_univ _,Or.inl ?_⟩⟩
    rwa [w.line _ _ _ e _ (Band.mem u)]
  obtain ⟨Y,b,rfl⟩ := List.mem_map.mp f
  have j := List.mem_append_left (X :: R) b
  rw [← e] at j
  have hY : Y.site ∈ sites L := List.mem_map_of_mem j
  obtain ⟨a',_⟩ := m.march.member hY
  obtain ⟨l,r⟩ := (p _ j).has a' (m.march.clean_site m.clean hY)
  obtain ⟨i,u,l'⟩ := (p _ n).reached c a h
  refine ⟨i,u,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨l,?_⟩⟩⟩
  rwa [w.prior _ _ _ e _ (Band.mem u) _ b _ r]

theorem Grid.base (w : Grid B A.normal v L C) (p : Ready h B v d L)
    (m : Slice h B A.zone (sites L)) (k : A.Active h B) (z : 2 < A.zone.card) :
    Base (view (symbols C) 0) (lights C) univ ∧ (lights C).Nonempty := by
  have t := fun X (x : X ∈ L) => w.lit p m k z x
  refine ⟨⟨w.upper _,subset_univ _,?_,?_⟩,?_⟩
  · intro i b
    rcases (mem_filter.mp b).2 with u|⟨j,r⟩
    · exact .inl u
    obtain ⟨X,n,a⟩ := w.all i
    obtain ⟨P,R,e⟩ := List.append_of_mem n
    obtain ⟨Y,y,u⟩ := w.sparse _ _ _ e _ a _ r
    obtain ⟨l,v,g⟩ := t Y (e.symm ▸ List.mem_append_left _ y)
    refine .inr ⟨l,g,?_⟩
    change C.2 i l ≠ 0
    rwa [w.prior _ _ _ e _ a _ y _ v,← w.prior _ _ _ e _ a _ y _ u]
  · intro i _ r
    simp only [lights,mem_filter,mem_univ,true_and,not_or,not_not,not_exists] at r
    exact r
  have v : L ≠ [] := by
    intro y
    have j := m.march
    rw [y,show sites ([] : List (Band I V K)) = [] from rfl] at j
    rw [j.last,card_empty] at z
    omega
  obtain ⟨X,n⟩ := List.exists_mem_of_ne_nil _ v
  obtain ⟨i,_,l⟩ := t X n
  exact ⟨i,l⟩

end FastLDMI.Arms.TF
