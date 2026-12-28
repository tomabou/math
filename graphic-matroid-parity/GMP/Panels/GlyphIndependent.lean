import GMP.Panels.GlyphNull

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


variable [Fintype V]

theorem Independent.patch (old : Independent p) (ins : Physical.Insertion c s t d b)
    (chart : Physical.Chart c M s p) :
    Independent (Physical.patch d M p b) := by
  obtain ⟨y,g⟩ := chart.pending d.g (ins.heads d.g ins.ok.gone ins.ok.arc.symm).1
  intro C zero
  have prev := old (transfer d t C) (fun a => (backward ins chart g C a).trans (zero a))
  have off (x : V) (ne : x ≠ d.bud) (nz : glyph (Physical.patch d M p b x) ≠ 0) :
      C x = 0 := by
    have tip : x ≠ d.tip := by
      rintro rfl
      exact nz ((congrArg glyph (Physical.patch_tip ins.ok)).trans nil)
    have head : x ≠ d.g := by
      rintro rfl
      exact nz ((congrArg glyph (Physical.patch_g ins.ok)).trans nil)
    have prior : d.old x := ⟨ne,tip⟩
    have e := prev x (old_nonzero ins chart g prior nz)
    simpa only [transfer,prior,head,↓reduceIte,add_zero] using e
  intro x nz
  by_cases ne : x ≠ d.bud
  · exact off x ne nz
  obtain rfl : x = d.bud := not_not.mp ne
  have e := zero y
  rw [sum_eq_single d.bud] at e
  · simpa [g,atom] using e
  · intro x _ ne
    by_cases hit : glyph (Physical.patch d M p b x) = 0
    · simp [hit]
    rw [off _ ne hit,zero_mul]
  simp

end GMP.Panels.Charted

