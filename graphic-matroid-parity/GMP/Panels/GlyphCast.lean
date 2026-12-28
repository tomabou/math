import GMP.Panels.GlyphTrace

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}


open scoped Classical

theorem nil : glyph (Physical.nil : Physical.Code V) = 0 := funext glyph_nil

theorem active (x : V) : glyph (Physical.unit x) ≠ 0 := by
  intro zero
  have e := congrFun zero x
  simp [atom] at e

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)

include ins chart

theorem transform (g : p d.g = Physical.unit y) (x a : V) :
    glyph (Physical.patch d M p b x) a =
      (if d.old x then glyph (p x) a else 0) +
        Physical.bit t.A d.tip x * glyph (p d.g) a := by
  by_cases bud : x = d.bud
  · subst x
    have hit : Adj t.A d.tip d.bud := ins.matrix ▸ ins.ok.bud_tip.symm
    simp [Pf.bit_one hit,Step2.old]
  by_cases tip : x = d.tip
  · subst x
    have none : ¬Adj t.A d.tip d.tip :=
      ins.matrix ▸ fun q => ins.ok.preserved.flip q rfl
    simp [Physical.patch_tip ins.ok,Physical.zero none,Step2.old]
  have prior : d.old x := ⟨bud,tip⟩
  rw [patch_old ins chart g prior,ite_eq_left prior,g,glyph_unit]

theorem old_nonzero (g : p d.g = Physical.unit y) (prior : d.old x)
    (nz : glyph (Physical.patch d M p b x) ≠ 0) : glyph (p x) ≠ 0 := by
  by_cases hit : Adj t.A d.tip x
  · rw [ins.matrix] at hit
    obtain ⟨inside,contact⟩ := (ins.ok.tip prior).mp hit
    obtain ⟨z,unit⟩ := chart.pending _ (ins.heads x inside contact.symm).1
    rw [unit]
    exact active _
  intro off
  apply nz
  funext i
  rw [patch_old ins chart g prior,Physical.zero hit,off]
  simp

end GMP.Panels.Charted
