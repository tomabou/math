import GMP.Common.Bundle

/-!
# Evaluating the new column by one paid boundary search
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

theorem bundle_name (ok : Valid h L) (gate : h.Passage r) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (first : (h.code x).1 = some v) :
    h.BoundaryName r i x (Trail.endpoint L (num v) (h.CutId i) (h.level x+1)) := by
  obtain ⟨l,walk⟩ := ok.real (h.direct_origin hi here first)
  obtain ⟨a,b,rfl,stay,gone,bound⟩ := h.aligned ok.lineage gate hi walk first here
  have yes : ∀ z ∈ a, Trail.below h i (h.level x+1) z.2 := by
    intro z m
    obtain ⟨inside,lv⟩ := stay z m
    exact ⟨Nat.lt_succ_iff.mpr lv.le,inside.1⟩
  rw [ok.step_prefix hi _ walk yes (fun z m a => gone z m a.2)]
  exact bound

theorem bundle_total (ok : Valid h L) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (first : (h.code x).1 = some v) :
    h.coefficients (h.bundle i x) =
      atom v + unitOf (Trail.endpoint L (num v) (h.CutId i) (h.level x+1)) := by
  have live := h.direct_origin hi here first
  funext u
  rw [Pi.add_apply,← ok.clipped live hi (h.level x+1) u]
  apply sum_congr rfl
  intro y _
  by_cases inside : y ∈ h.members i
  · have eq : h.bundle i x y = h.pathMark v y := by rw [h.bundle_eq first,limitTo,ite_eq_left inside]
    by_cases nz : h.bundle i x y ≠ 0
    · have lv := (h.slab ok hi here y nz).2.1
      rw [eq,ite_eq_left (show Trail.below h i (h.level x+1) y from
        ⟨Nat.lt_succ_iff.mpr lv.le,inside⟩)]
    rw [← eq,not_not.mp nz,zero_mul,zero_mul]
  have no : ¬Trail.below h i (h.level x+1) y := fun p => inside p.2
  rw [h.bundle_eq first,limitTo,ite_eq_right inside,zero_mul,ite_eq_right no,mul_zero]

def Provides (r : ℕ → Node n m) (i : ℕ) (x v : Node n m) (L : Library) (z : Library × ℕ) :=
  z.1 = L ∧ Original G s z.2 ∧ h.BoundaryName r i x z.2 ∧
    h.coefficients (h.bundle i x) = atom v + unitOf z.2

theorem single (ok : Valid h L) (gate : h.Passage r) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (first : (h.code x).1 = some v) :
    h.Provides r i x v L (Trail.point (L,num v,h.CutId i,h.level x+1)).1 := by
  rw [Trail.point_eq]
  exact ⟨rfl,ok.original (h.direct_origin hi here first) _,
    h.bundle_name ok gate hi here first,h.bundle_total ok hi here first⟩

end GMP.Panels.FrozenChart
