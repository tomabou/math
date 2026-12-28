import GMP.Panels.GlyphEdges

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

theorem unit (hit : Physical.patch d M p b x = Physical.unit i) :
    ∃ z, p z = Physical.unit i := by
  by_cases bud : x = d.bud
  · subst x
    exact ⟨d.g,by simpa only [Physical.patch_bud] using hit⟩
  by_cases tip : x = d.tip
  · subst x
    rw [Physical.patch_tip ins.ok] at hit
    cases hit
  by_cases head : x = d.g
  · subst x
    rw [Physical.patch_g ins.ok] at hit
    cases hit
  rw [Physical.patch_old ⟨bud,tip⟩ head] at hit
  split at hit
  · obtain ⟨_,g,_⟩ := root ins chart
    simp [g,Physical.both,Physical.unit] at hit
  exact ⟨x,hit⟩

include w

theorem next_arc (hit : (Physical.patch d M p b x).2 = some j) :
    c.real j = true ∧ (Physical.patch d M p b x).1 ≠ none ∧ t.labeled x = true := by
  rcases arc ins chart hit with ⟨eq,nz⟩|⟨i,eq,_,_,lab,real⟩
  · rw [eq]
    exact ⟨(w.paired nz).1,(w.paired nz).2,ins.mono _ (w.labeled nz)⟩
  rw [eq]
  exact ⟨real,by simp,lab⟩

omit w in
theorem before (x : V) (hit : Physical.patch d M p b x = (some i,some j)) :
    p x = (some i,some j) ∨
      (p x = Physical.unit i ∧ p d.g = Physical.unit j) := by
  rcases arc ins chart (show (Physical.patch d M p b x).2 = some j by rw [hit]) with
    ⟨eq,_⟩|⟨i',eq,unit,g,_,_⟩
  · exact .inl (eq.symm.trans hit)
  obtain rfl : i' = i := Option.some.inj (congrArg Prod.fst (eq.symm.trans hit))
  exact .inr ⟨unit,g⟩

end Woods
end GMP.Panels.Charted
