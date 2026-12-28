import GMP.Common.Aligned
import GMP.Common.Roll
import GMP.Local.Slices
import GMP.Trail.Real

/-!
# The column replacing a single direct exit

The new column is indexed by the old physical position. Its signal
uses exactly the part of the path inside the direct shell.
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

theorem bundle_eq (first : (h.code x).1 = some v) (i : ℕ) :
    h.bundle i x = h.limitTo i (h.pathMark v) := by rw [bundle,first]

theorem direct_origin (hi : h.family.keep k i) (mx : h.exposedHere i x)
    (first : (h.code x).1 = some v) : (config G.matrix s).real v = true :=
  h.physical.origin _ (h.member_known hi.1 mx.1) _ (.inl first)

def Slab (i : ℕ) (x : Node n m) :=
  ∀ y, h.bundle i x y ≠ 0 → h.exposedHere i y ∧ h.level y = h.level x ∧ t.Listed y

theorem slab (ok : Valid h L) (hi : h.family.keep k i) (here : h.exposedHere i x) :
    h.Slab i x := by
  obtain ⟨r,gate⟩ := h.passage ok.lineage
  intro y nz
  cases first : (h.code x).1 with
  | none => simp [bundle,first] at nz
  | some v =>
    rw [h.bundle_eq first] at nz
    obtain ⟨my,marked⟩ := h.limit_support nz
    obtain ⟨l,walk⟩ := ok.real (h.direct_origin hi here first)
    obtain ⟨a,b,rfl,stay,gone,bound⟩ := h.aligned ok.lineage gate hi walk first here
    obtain ⟨⟨w,u⟩,mem,eq⟩ := List.mem_map.mp ((ok.path_iff walk y).mp marked)
    change u = y at eq
    subst u
    have left := (List.mem_append.mp mem).resolve_right (fun e => gone _ e my)
    obtain ⟨direct,level⟩ := stay _ left
    exact ⟨direct,level,h.direct_listed ok.lineage hi.1 my
      (Option.ne_none_iff_exists'.mpr ⟨w,walk.item mem⟩)⟩

end GMP.Panels.FrozenChart
