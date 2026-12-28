import GMP.Panels.GlyphForest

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


theorem retain (prior : d.old x) (ne : x ≠ d.g) :
    (Physical.patch d M p b x).1 = (p x).1 := by
  rw [Physical.patch_old prior ne]
  split
  · next e => rw [e.1]; rfl
  rfl

include ins

theorem migrate (hit : (Physical.patch d M p b x).1 = some i) :
    ∃ z, (p z).1 = some i ∧ x = (if z = d.g then d.bud else z) := by
  by_cases bud : x = d.bud
  · subst x
    exact ⟨d.g,by simpa only [Physical.patch_bud] using hit,by simp⟩
  by_cases tip : x = d.tip
  · subst x
    rw [Physical.patch_tip ins.ok] at hit
    contradiction
  by_cases head : x = d.g
  · subst x
    rw [Physical.patch_g ins.ok] at hit
    contradiction
  exact ⟨x,(retain (M := M) (p := p) (b := b) ⟨bud,tip⟩ head).symm.trans hit,
    (ite_eq_right head).symm⟩

include w

theorem single (left : (Physical.patch d M p b x).1 = some i)
    (right : (Physical.patch d M p b y).1 = some i) : x = y := by
  obtain ⟨u,hu,l⟩ := migrate ins left
  obtain ⟨v,hv,r⟩ := migrate ins right
  obtain rfl := w.unique hu hv
  exact l.trans r.symm

end Woods
end GMP.Panels.Charted
