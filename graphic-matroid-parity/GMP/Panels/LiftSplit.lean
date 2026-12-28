import GMP.Panels.LiftNames

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {f : Node n m × Node n m → Node n m} {v : Node n m}

open scoped Classical

theorem split_projected (hi : h.family.keep k i)
    (c : Charted (config G.matrix s) t h.code f) (Q : UMP.Selection m) (v x : Node n m) :
    h.projected i Q x * glyph (h.code x) v =
      h.directPart i Q x * glyph (h.code x) v +
      ∑ j ∈ h.children i, if h.reaches i Q j then
        (h.projected j Q x * glyph (h.code x) v) * h.multiplier i j Q else 0 := by
  have vanishes (j) (notin : x ∉ h.members j) : h.projected j Q x = 0 := by
    by_contra nz
    exact notin (mem_inter.mp (h.projection nz).2.1).1
  by_cases deeper : ∃ j ∈ h.children i, x ∈ h.members j
  · obtain ⟨j,m,mx⟩ := deeper
    obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
    have nd : ¬ h.exposedHere i x := fun d => d.2 j m mx
    rw [directPart,ite_eq_right nd,zero_mul,zero_add,sum_eq_single_of_mem j m]
    · split
      · next r => rw [h.project_child hi hj sub.1 mx r.2]; ring
      · next nr => exact of_not_not (fun nz => nr (h.live_child hi c m mx nz))
    · intro u mu ne
      have out := disjoint_left.mp (h.child_disjoint m mu ne.symm) mx
      simp [vanishes u out]
  · push Not at deeper
    rw [sum_eq_zero (fun j m => by simp [vanishes j (deeper j m)]),add_zero]
    by_cases inside : x ∈ h.members i
    · rw [directPart,ite_eq_left (show h.exposedHere i x from ⟨inside,deeper⟩)]
    · simp [directPart,exposedHere,inside,vanishes i inside]

theorem split_lifted (hi : h.family.keep k i)
    (c : Charted (config G.matrix s) t h.code f) (Q : UMP.Selection m) (v : Node n m) :
    h.lifted i Q v =
      (∑ x, h.directPart i Q x * glyph (h.code x) v) +
      ∑ j ∈ h.children i, if h.reaches i Q j then
        h.lifted j Q v * h.multiplier i j Q else 0 := by
  rw [lifted]
  simp_rw [h.split_projected hi c Q v]
  rw [sum_add_distrib,sum_comm (t := h.children i)]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases a : h.reaches i Q j
  · simp only [a,↓reduceIte,lifted,sum_mul]
  · simp [a]

theorem from_child (w : h.Witness i Q)
    (c : Charted (config G.matrix s) t h.code f)
    (mj : j ∈ h.children i) (r : h.reaches i Q j) (v : Node n m) :
    h.lifted i Q v = h.lifted j Q v * h.multiplier i j Q := by
  obtain ⟨empty,unique⟩ := w.saturated mj r
  have zero : ∑ x, h.directPart i Q x * glyph (h.code x) v = 0 := by
    by_contra nz
    have mem := h.direct_names w.keep c nz
    simp [empty] at mem
  rw [h.split_lifted w.keep c,zero,zero_add,sum_eq_single_of_mem j mj,ite_eq_left r]
  intro u mu ne
  exact ite_eq_right (mt (unique u mu) ne)

theorem all_direct (hi : h.family.keep k i)
    (c : Charted (config G.matrix s) t h.code f)
    (none : ∀ j ∈ h.children i, ¬h.reaches i Q j) :
    h.names i Q ⊆ (h.tokens i Q).image (originalName t f) := by
  intro v mv
  have nz := h.mem_names.mp mv
  rw [h.split_lifted hi c,sum_eq_zero (fun j m => ite_eq_right (none j m)),add_zero] at nz
  exact h.direct_names hi c nz

end GMP.Panels.FrozenChart
