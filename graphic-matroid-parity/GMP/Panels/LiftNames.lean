import GMP.Panels.PhysicalNames

/-!
# Coordinates of a tight shell cofactor in the input dictionary
-/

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

noncomputable def lifted (i : ℕ) (Q : UMP.Selection m) (v : Node n m) : Bit :=
  ∑ x, h.projected i Q x * glyph (h.code x) v

noncomputable def names (i : ℕ) (Q : UMP.Selection m) : Finset (Node n m) :=
  univ.filter (fun v => h.lifted i Q v ≠ 0)

@[simp] theorem mem_names : v ∈ h.names i Q ↔ h.lifted i Q v ≠ 0 := by
  simp [names]

theorem direct_names (hi : h.family.keep k i)
    (c : Charted (config G.matrix s) t h.code f)
    (nz : ∑ x, h.directPart i Q x * glyph (h.code x) v ≠ 0) :
    v ∈ (h.tokens i Q).image (originalName t f) := by
  rw [c.expand _ (fun x ne => .inl (h.member_known hi.1 (h.direct_nonzero ne).1.1))] at nz
  by_cases raw :
      ∑ x, h.directPart i Q x * (if (config G.matrix s).real x then atom x v else 0) = 0
  · rw [raw,zero_add] at nz
    obtain ⟨e,m,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨edge,unit⟩ := mul_ne_zero_iff.mp hit
    have eq : f e = v := by simpa [atom] using unit
    exact mem_image.mpr ⟨e.2,h.direct_cross hi m edge,(original_bud h.walls m f).trans eq⟩
  · obtain ⟨x,_,hit⟩ := exists_ne_zero_of_sum_ne_zero raw
    obtain ⟨d,unit⟩ := mul_ne_zero_iff.mp hit
    obtain ⟨here,proj⟩ := h.direct_nonzero d
    rcases x with ⟨p,b⟩|x
    · have eq : Sum.inl (p,b) = v := by simpa [config,setup,atom] using unit
      exact mem_image.mpr ⟨_,h.real_token hi here proj,(original_real h.no_real_dummy f).trans eq⟩
    · simp [config,setup] at unit

theorem silent_tip (c : Charted (config G.matrix s) t h.code f)
    (known : t.known x = true) (tip : h.isTip x) (v : Node n m) :
    glyph (h.code x) v = 0 := by
  obtain ⟨e,me,rfl⟩ := tip
  rw [c.coordinates _ (.inl known)]
  have quiet : (config G.matrix s).real e.1 = false := by
    obtain ⟨u,b,eq⟩ := h.dummy me
    rw [eq]
    rfl
  simp [quiet, sum_eq_zero (s := t.dummy) (f := fun u =>
    Physical.bit t.A u.1 e.1 * atom (f u) v)
    (fun _ mem => by rw [Physical.zero (h.walls.separate _ mem _ me),zero_mul])]

theorem live_child (hi : h.family.keep k i)
    (c : Charted (config G.matrix s) t h.code f)
    (m : j ∈ h.children i) (mx : x ∈ h.members j)
    (nz : h.projected i Q x * glyph (h.code x) v ≠ 0) : h.reaches i Q j := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  obtain ⟨p,g⟩ := mul_ne_zero_iff.mp nz
  have eq := h.inherited hi hj sub.1 mx p
  refine ⟨?_,eq⟩
  by_contra off
  rw [h.project_child hi hj sub.1 mx eq] at p
  obtain ⟨_,z,w⟩ := h.projection (mul_ne_zero_iff.mp p).1
  obtain ⟨M,on⟩ := (Pf.exposed w).2
  exact g (h.silent_tip c (h.member_known hj.1 mx) (h.empty_tip hj off z on) v)

end GMP.Panels.FrozenChart
