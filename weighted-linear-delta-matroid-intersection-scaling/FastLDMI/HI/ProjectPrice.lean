import FastLDMI.HI.Projection

/-!
# Prices and grades survive projection
-/
namespace FastLDMI.HI
open LDMI Finset Frozen

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] {F : Frozen T I R K} {B : Mat (V T I R) K}
    {w : Finset R} {j : R} {x y : V T I R} {d : ℕ}
    {e u : Finset (V T I R) × ℕ}

def Frozen.project (F : Frozen T I R K) (B : Mat (V T I R) K) (w : Finset R) :
    Frozen T I R K :=
  ⟨B,w,F.cuts.map (trimEdge w),F.p⟩

namespace Frozen
theorem project_dist (hx : x ∈ slots univ univ w) (hy : y ∈ slots univ univ w) :
    CutList.dist (F.project B w).cuts x y = CutList.dist F.cuts x y := by
  simp [project,trimEdge,CutList.dist,Function.comp_def,hx,hy]

theorem project_level (hx : x ∈ slots univ univ w) :
    (F.project B w).level d x = F.level d x := by
  simp [project,trimEdge,level,time,mass,Function.comp_def,hx]

theorem project_clear (m : Clear F.cuts x) : Clear (F.project B w).cuts x := by
  intro e he hx
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp he
  exact m _ mu (mem_trim.mp hx).1

theorem project_grades (g : Grades F d) (sub : w ⊆ F.used) : Grades (F.project B w) d := by
  constructor
  · intro j m
    change j ∈ w at m
    rw [project_level (mem_bud.mpr m),project_level (mem_tip.mpr m)]
    exact g.auxiliary _ (sub m)
  intro i
  rw [project_level (mem_fst.mpr (mem_univ _)),project_level (mem_snd.mpr (mem_univ _))]
  rcases g.real i with ⟨a,b,p,q⟩|⟨⟨e,he,a,b⟩,r⟩
  · exact .inl ⟨project_clear a,project_clear b,p,q⟩
  exact .inr ⟨⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,mem_trim.mpr ⟨a,mem_fst.mpr (mem_univ _)⟩,
    mem_trim.mpr ⟨b,mem_snd.mpr (mem_univ _)⟩⟩,r⟩

end Frozen

variable [Fintype R] [Field K] {M : Mat (Axes T I) K} {time : R → ℕ}

namespace Prepared
variable (p : Prepared F M d time)
include p

theorem project_atCut (he : e ∈ F.cuts) :
    (F.project B w).atCut d (trim w e.1) = F.atCut d e.1 := by
  simp only [atCut,project,List.map_map]
  congr 2
  apply List.map_congr_left
  intro u hu
  simp [trimEdge,p.trim_subset he hu]

theorem project_safe (r : Remnant F M time B F.keep) :
    Safe B F.keep (F.project B F.keep).cuts F.p d := by
  refine ⟨?_,p.dual.terminal,p.dual.real,?_,?_⟩
  · intro e m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact trim_proper (p.dual.proper _ mu) mu
  · intro j m
    rw [project_dist (mem_bud.mpr m) (mem_tip.mpr m)]
    exact p.dual.auxiliary _ (r.sub m)
  intro x y edge
  rw [project_dist (r.support _ _ edge) (r.support _ _ (r.same.alt.flip edge))]
  exact r.lower _ _ edge

end Prepared
end FastLDMI.HI
