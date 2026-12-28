import GMP.Panels.GlyphAscent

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

theorem old_of_first (bank : c.Census s) (walls : TipWalls s)
    (rb : c.real d.bud = false) (rt : c.real d.tip = false)
    (real : c.real i = true) (hit : (p x).1 = some i) : d.old x := by
  cases known : s.known x with
  | false =>
    rw [chart.unknown x known] at hit
    obtain rfl : x = i := Option.some.inj hit
    exact ⟨fun e => Bool.noConfusion (real.symm.trans ((congrArg _ e).trans rb)),
      fun e => Bool.noConfusion (real.symm.trans ((congrArg _ e).trans rt))⟩
  | true =>
    rcases bank.2 _ known with r|⟨e,me,rfl|rfl⟩
    · exact ⟨fun e => Bool.noConfusion (r.symm.trans ((congrArg _ e).trans rb)),
        fun e => Bool.noConfusion (r.symm.trans ((congrArg _ e).trans rt))⟩
    · exact ins.ok.old_of_adj (walls.own e me)
    · exact ins.ok.old_of_adj (walls.own e me).symm

theorem new_head (hit : (Physical.patch d M p b x).2 = some j)
    (unit : p x = Physical.unit i) : d.inside x = true ∧ Adj s.A x d.c := by
  by_cases bud : x = d.bud
  · subst x
    obtain ⟨_,g,_⟩ := root ins chart
    rw [Physical.patch_bud,g] at hit
    contradiction
  by_cases tip : x = d.tip
  · subst x
    rw [Physical.patch_tip ins.ok] at hit
    contradiction
  by_cases g : x = d.g
  · subst x
    rw [Physical.patch_g ins.ok] at hit
    contradiction
  rw [Physical.patch_old ⟨bud,tip⟩ g] at hit
  split at hit
  · next e =>
    obtain ⟨rfl,change⟩ := e
    exact ((Physical.shift_iff ins.ok chart.sound ins.whole).mp change).2
  rw [unit] at hit
  contradiction

end Woods
end GMP.Panels.Charted

