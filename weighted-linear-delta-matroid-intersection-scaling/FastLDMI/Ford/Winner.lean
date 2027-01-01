import FastLDMI.Ford.Crown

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

variable {m₀ : Crown h H l} {w₀ : Trek h B s f (A :: P) w}


namespace Step
include r

theorem before (y : ¬sees h B A.zone A.normal g) (b : High H l h B t f g u) :
    High H l h B s f g u :=
  ⟨b.1.lift r.tail,fun v m j => b.2 v m (r.skip y j)⟩

theorem empty (y : ¬sees h B A.zone A.normal g) (b : ¬sees h B t f g) :
    ¬sees h B s f g := by
  rintro ⟨a,n,z,x⟩
  exact b (r.skip y (u:=a) ⟨⟨n,z,nonempty_of_test x⟩,x⟩).seen

include w₀

theorem force (a : Won h B A g u) (n : ¬sees h B t f (B A.pivot)) :
    f A.pivot ≠ 0 := by
  let y := Arms.piece A.zone g
  have q (i) (b : i ∈ A.zone) : y i = g i := if_pos b
  have j : ¬A.off y := (r.here.iff r.left).mp
    ((Hit.seen (f:=A.normal) (s:=A.zone) a).change
      (fun _ m => ⟨rfl,(q _ m).symm⟩))
  obtain ⟨b,k,y₁,y₂⟩ := (w₀.iff y).mpr ⟨_,.head _,j⟩
  rcases r.cut (g:=y) (u:=b) ⟨⟨k,y₁,nonempty_of_test y₂⟩,y₂⟩ with x|⟨_,u⟩
  · exact (x.seen.flip.nonzero (fun _ m => if_neg
      (disjoint_left.mp r.split.disjoint.symm m))).elim
  rcases u with ⟨_,p⟩|x
  · exact p
  exact (n x.seen).elim

include m₀

theorem winner (x : Best H l h B A g a) (y : End H l h B t f (B A.pivot) b) :
    High H l h B s f g (a ∪ b) := by
  have u : Finish h B t f A b := by
    rcases y with ⟨p,k⟩|k
    · exact .inl ⟨p,r.force (w₀:=w₀) x.1 k⟩
    exact .inr k.1
  refine ⟨r.join x.1 u,fun v j m => ?_⟩
  have d := m₀.part r.here.whole j subset_union_left x.1.1.sub
  rcases r.cut m with e|⟨a₁,b₁⟩
  · obtain ⟨i,y'⟩ := m₀.present x.1.1 r.here.whole d
    obtain ⟨k,y⟩ := mem_inter.mp y'
    exact (disjoint_left.mp r.split.disjoint y (e.1.sub (mem_inter.mp k).1)).elim
  have h := x.2 _ d a₁
  have g : b ⊆ t := by
    rcases u with ⟨rfl,_⟩|u
    · exact empty_subset _
    exact u.1.sub
  have j₁ := y.maximal m₀ r.right.whole b₁ (m₀.part r.right.whole j subset_union_right g)
  rw [h,j₁,r.expand m.1.sub]
end Step


end
end FastLDMI.Ford
