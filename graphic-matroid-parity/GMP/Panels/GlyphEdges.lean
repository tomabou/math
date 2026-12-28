import GMP.Panels.GlyphFirst

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

namespace Woods

variable (w : Woods c s p) (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p) {i j : V}


include ins chart

theorem root : ∃ y, p d.g = Physical.unit y ∧ c.real y = true := by
  obtain ⟨y,g⟩ := chart.pending d.g (ins.heads d.g ins.ok.gone ins.ok.arc.symm).1
  exact ⟨y,g,chart.real (ins.added _ ins.ok.old_g (ins.marked _ ins.ok.gone))
    (by rw [g,Physical.uses_unit])⟩

theorem arc (nz : (Physical.patch d M p b x).2 = some j) :
    (Physical.patch d M p b x = p x ∧ (p x).2 = some j) ∨
    (∃ i, Physical.patch d M p b x = (some i,some j) ∧ p x = Physical.unit i ∧
      p d.g = Physical.unit j ∧ t.labeled x = true ∧ c.real j = true) := by
  obtain ⟨v,g,real⟩ := root ins chart
  by_cases bud : x = d.bud
  · subst x
    rw [Physical.patch_bud,g] at nz
    contradiction
  by_cases tip : x = d.tip
  · subst x
    rw [Physical.patch_tip ins.ok] at nz
    contradiction
  by_cases head : x = d.g
  · subst x
    rw [Physical.patch_g ins.ok] at nz
    contradiction
  rw [Physical.patch_old ⟨bud,tip⟩ head] at nz ⊢
  split at nz
  · next e =>
    obtain ⟨rfl,shift⟩ := e
    obtain ⟨_,inside,hit⟩ := (Physical.shift_iff ins.ok chart.sound ins.whole).mp shift
    obtain ⟨lab,new⟩ := ins.heads _ inside hit
    obtain ⟨i,unit⟩ := chart.pending _ lab
    rw [unit,g] at nz
    obtain rfl : v = j := Option.some.inj nz
    right
    refine ⟨i,?_,unit,g,new,real⟩
    rw [ite_eq_left ⟨rfl,shift⟩,unit,g]
    rfl
  · next no => exact .inl ⟨ite_eq_right no,nz⟩

end Woods
end GMP.Panels.Charted

