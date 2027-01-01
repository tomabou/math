import FastLDMI.Coast.Switch

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

open Arms.TJ
variable {f : Site V K → V} {l r : List V}


theorem Exit.rotate (z : Exit h q B A P X) (w : Journey h B A.zone (P ++ X :: R) t)
    (b : ∀ Y ∈ P ++ X :: R, Turn Y (f Y)) :
    Exit h q B A (P.map (turns f)) (turns f X) := by
  rcases z with n|⟨L,M,s,u,v,a,g,rfl,k,e,j,r,p,y,m⟩
  · exact Or.inl n
  have l (Y) (n : Y ∈ L) := b _ (List.mem_append_left _ (List.mem_append_left _ n))
  have z (Y) (n : Y ∈ M ++ [X]) : Y ∈ (L ++ M) ++ X :: R := by
    simp only [List.mem_append,List.mem_singleton,List.mem_cons] at n ⊢;tauto
  refine Or.inr ⟨_,_,_,_,_,a,g,List.map_append,k.rotate f l,e,j,r,p,?_,?_⟩
  · intro Z n
    change Z ∈ M.map (turns f) ++ [turns f X] at n
    rw [←List.map_singleton,←List.map_append] at n
    obtain ⟨Y,d,rfl⟩ := List.mem_map.mp n
    have o := (w.member (z _ d)).1
    exact ⟨(y _ d).1,fun _ h => (y _ d).2 _ (mt ((b Y (z _ d)).off o.mem o.one).mpr h)⟩
  rcases m with x|⟨Y,d,x⟩
  · exact .inl x
  exact .inr ⟨_,List.mem_map_of_mem d,replace k.journey d (l _ d) r
    (subset_union_right.trans subset_union_left) x⟩

theorem Route.rotate (z : Route h q B A P t) (f : Site V K → V)
    (b : ∀ Y ∈ P, Turn Y (f Y)) : Route h q B A (P.map (turns f)) t := by
  refine ⟨z.lane.rotate f b,?_,?_⟩
  · intro L X R y
    obtain ⟨l,u,rfl,rfl,g⟩ := List.map_eq_append_iff.mp y
    obtain ⟨i,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp g
    exact (z.exit l i r rfl).rotate z.lane.journey b
  intro X m
  obtain ⟨Y,k,rfl⟩ := List.mem_map.mp m
  exact (z.row _ k).imp_right fun a => change_row a (b _ k)

theorem Plan.rotate (z : Plan h q B A p H l r P t) (f : Site V K → V)
    (b : ∀ Y ∈ P, Turn Y (f Y)) : Plan h q B A p H l r (P.map (turns f)) t :=
  ⟨z.fielding,z.calm,z.active,z.route.rotate f b,z.tail⟩


end
end FastLDMI.Coast
