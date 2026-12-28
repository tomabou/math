import GMP.Common.Remove

/-!
# Recovering an original scan slot with at most two new signals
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

theorem clipped_outside (ok : Valid h L) (hi : h.family.keep k i)
    (out : y ∉ h.members i) (first : (h.code y).1 = some v)
    (live : (config G.matrix s).real v = true) : h.limitTo i (h.pathMark v) = 0 := by
  obtain ⟨l,walk⟩ := ok.real live
  obtain ⟨z,zs,rfl,key⟩ := walk.cons
  obtain rfl := (h.codeForest ok.lineage).unique key first
  funext u
  by_contra nz
  obtain ⟨mem,on⟩ := h.limit_support nz
  obtain ⟨s,m,e⟩ := List.mem_map.mp ((ok.path_iff walk u).mp on)
  exact h.gone_after ok.lineage hi walk out _ m (e.symm ▸ mem)

theorem invert (ok : Valid h L) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (listed : t.Listed x) :
    atom x = h.bundle i x ∨
      ∃ y, h.exposedHere i y ∧ h.level y = h.level x ∧ t.Listed y ∧
        atom x = h.bundle i x + h.bundle i y := by
  have forest := h.codeForest ok.lineage
  have some : (h.code x).1 ≠ none := by
    intro no
    apply h.label_nonzero ok.lineage listed
    have other : (h.code x).2 = none := by
      cases eq : (h.code x).2 with
      | none => rfl
      | some a => exact ((forest.paired eq).2 no).elim
    funext z
    simp [glyph,no,other]
  obtain ⟨v,first⟩ := Option.ne_none_iff_exists'.mp some
  rw [h.bundle_eq first]
  cases tail : (h.code x).2 with
  | none =>
    exact .inl (by rw [h.end_label ok.lineage listed (Prod.ext first tail),h.restrict_atom here.1])
  | some w =>
    have live := (forest.paired tail).1
    obtain ⟨y,head⟩ := forest.complete w live
    rw [h.step_label ok.lineage listed (Prod.ext first tail),
      h.restrict_plus,h.restrict_atom here.1]
    by_cases yes : y ∈ h.members i
    · obtain ⟨there,lv⟩ := h.continues_inside ok.lineage hi here tail head yes
      exact .inr ⟨y,there,lv,h.direct_listed ok.lineage hi.1 yes
        (Option.ne_none_iff_exists'.mpr ⟨w,head⟩),by
          rw [h.bundle_eq head]
          funext z
          simp only [Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]⟩
    exact .inl (by rw [h.clipped_outside ok hi yes head live,add_zero])

end GMP.Panels.FrozenChart
