import FastLDMI.Dale.Field

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}


namespace Input
include x

theorem fan : Spoke.Fan ⟨C.hub,C.form,f⟩ C.star := by
  rcases x.major with v|v
  · simp only [v.1];exact ⟨by simp,by simp⟩
  exact ⟨fun i a j b => ((v.fiber i).mp a).trans ((v.fiber j).mp b).symm,v.empty⟩

theorem setup : SetUp C.hub C.form univ f C.star (long C.star p C.arms) r := by
  refine ⟨x.calm,x.fan,x.rowOrder,by simp,?_⟩
  rcases x.active with g|⟨i,y,t⟩
  · exact .inl g
  rcases x.major with v|v
  · simp [v.2.1] at y
  have e := (v.mem _).mp y
  exact .inr ⟨p,v.simple,i,(v.fiber _).mp e.1,e.2,t⟩

theorem crown : Crown C.hub C.star C.arms := by
  rcases x.major with v|v
  · rw [v.1,v.2.1];exact ⟨by simp,by simp⟩
  constructor
  · intro i n j m k
    have t := m.trans ((v.fiber i).mp n)
    exact (v.mem _).mpr ⟨(v.fiber _).mpr t,fun a => k (t.trans a.symm)⟩
  intro i n j m
  exact x.fan.together _ ((v.mem _).mp m).1 _ ((v.mem _).mp n).1

theorem marks (n : i ∈ C.arms) : i ∈ C.star := by
  rcases x.major with v|v
  · simp [v.2.1] at n
  exact ((v.mem _).mp n).1

theorem fullStar (n : (flag C.star p A).val) :
    Fielding C.hub q C.form C.star p C.arms r := by
  rcases x.major with v|v
  · have e := ((flag_ok _ _ _).1.mp n).1
    simp [v.1] at e
  exact v

include y₀ z

theorem bridge : Bridge C s f A t (flag C.star p A).val := by
  refine ⟨y₀,⟨_,_,z⟩,x.crown,fun _ => x.marks,?_,?_⟩
  · intro u i n
    have y := x.fullStar u
    exact y₀.here.whole _ ((flag_ok _ _ _).1.mp u).2 i (((y.fiber i).mp n).trans y.fixed.symm)
  intro u
  apply disjoint_left.mpr
  intro i n v
  have m : p ∈ C.star := by
    rcases x.major with r|r
    · simp [r.1] at v
    exact r.pivot
  exact Bool.false_ne_true (u.symm.trans ((flag_ok _ _ _).1.mpr
    ⟨m,y₀.here.whole i n p (x.fan.together p m i v)⟩))

end Input


end
end FastLDMI.Dale
