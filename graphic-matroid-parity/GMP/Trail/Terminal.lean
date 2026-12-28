import GMP.Trail.Outside
import GMP.Trail.Initial

/-!
# Exact test for escape from a frozen cut
-/

namespace GMP.Panels.FrozenChart

open GMP.Search GMP.Search.Ordered.Input UMP.HI

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}

def EndOutside (h : FrozenChart G s t k a) (i : Node n m) (j : ℕ) : Prop :=
  ∃ x, h.pathMark i x ≠ 0 ∧ x ∉ h.members j

end GMP.Panels.FrozenChart

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

namespace Valid

theorem member_initial (ok : Valid h L) (hi : h.family.keep k j) :
    Initial h.code (fun x => x ∈ h.members j) :=
  fun l r => h.arc_inside ok.lineage hi l r

theorem isIn_iff (ok : Valid h L) (hi : h.family.keep k j)
    (first : (h.code x).1 = some i) :
    isIn (L,num i,h.CutId j) = true ↔ x ∈ h.members j := by
  simp only [isIn,ok.get first,ok.source,source,Bool.and_eq_true,decide_eq_true_eq]
  exact h.contains_raw hi _

theorem escape (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (hi : h.family.keep k j) :
    isIn (L,endId L (num i),h.CutId j) = true ↔ ¬h.EndOutside i j := by
  obtain ⟨l,walk⟩ := ok.real live
  obtain ⟨d,r,z,rfl,all⟩ := walk.finish (ok.member_initial hi)
  have t := ok.follows walk
  have le := ok.length walk
  have eq : endId L (num i) = num r := by
    simp only [ids,List.map_append,List.map_singleton] at t le
    exact end_of ok.ready t le
  have mem : (r,z) ∈ d ++ [(r,z)] := by simp
  rw [eq,ok.isIn_iff hi (walk.item mem)]
  constructor
  · rintro yes ⟨x,on,ne⟩
    exact ne (all yes _ ((ok.path_iff walk x).mp on))
  intro no
  exact of_not_not (fun bad => no ⟨z,(ok.path_iff walk z).mpr
    (List.mem_map.mpr ⟨_,mem,rfl⟩),bad⟩)

open scoped Classical in
theorem outside_value (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (hi : h.family.keep k j) :
    (outside (L,num i,h.CutId j)).1 = (L,if h.EndOutside i j then 1 else 0) := by
  rw [outside_eq]
  by_cases e : h.EndOutside i j
  · rw [ite_eq_right (fun yes => ((ok.escape live hi).mp yes) e),ite_eq_left e]
  rw [ite_eq_left ((ok.escape live hi).mpr e),ite_eq_right e]

end Valid
end GMP.Trail
