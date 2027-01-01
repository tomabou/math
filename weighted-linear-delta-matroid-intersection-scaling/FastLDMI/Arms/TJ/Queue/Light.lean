import FastLDMI.Arms.TJ.Queue.Lead

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable [DecidableEq K]

theorem light_src : src a₀ ∈ lights (feed π J H) :=
  mem_filter.mpr ⟨mem_univ _,Or.inl one_ne_zero⟩

theorem light_head (e : (J (π a₀)).1 i ≠ 0) :
    Lane.pos i ∈ lights (feed π J H) :=
  mem_filter.mpr ⟨mem_univ _,.inr ⟨src a₀,e⟩⟩

theorem light_row (e : H i p ≠ 0) :
    Lane.pos i ∈ lights (feed π J H) :=
  mem_filter.mpr ⟨mem_univ _,.inr ⟨Lane.pos p,e⟩⟩

theorem Program.bright (w : Program h B s l C v z L J T π H)
    (n : X ∈ L) : ∃ i ∈ X.via, Lane.pos i ∈ lights (feed π J H) := by
  have q := w.scheme
  have m := q.slice
  have y : X.site ∈ sites L := List.mem_map_of_mem n
  have c := m.march.clean_site m.clean y
  obtain ⟨P,R,e⟩ := List.append_of_mem n
  have b := m.march
  rw [e,sites,List.map_append,List.map_cons] at b
  obtain ⟨t,o,j⟩ := b.split
  obtain ⟨s,a,rfl,f,_⟩ := j.step
  rcases awake q.span o f a m.clean with ⟨j,u,r⟩|⟨Y,p,r⟩
  · obtain ⟨i,m,t⟩ := (q.ready _ n).reached c a r
    obtain ⟨a₀,rfl⟩ := w.source.cover _ u
    refine ⟨i,m,light_head (a₀:=a₀) ?_⟩
    rwa [(q.faces _ u).line _ _ _ e _ (Band.mem m)]
  obtain ⟨Y,b,rfl⟩ := List.mem_map.mp p
  have j := List.mem_append_left (X :: R) b
  rw [← e] at j
  have hY : Y.site ∈ sites L := List.mem_map_of_mem j
  obtain ⟨a',_⟩ := m.march.member hY
  obtain ⟨l,v'⟩ := (q.ready _ j).has a' (m.march.clean_site m.clean hY)
  obtain ⟨i,u,l'⟩ := (q.ready _ n).reached c a r
  obtain ⟨a₀⟩ := w.nonempty
  have y := w.source.listed a₀
  refine ⟨i,u,light_row (p:=l) ?_⟩
  rwa [← w.fit _ y,(q.faces _ y).prior _ _ _ e _ (Band.mem u) _ b _ v']

end Queue

end
end FastLDMI.Arms.TJ
