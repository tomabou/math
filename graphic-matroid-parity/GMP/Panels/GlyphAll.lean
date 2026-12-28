import GMP.Panels.GlyphRanks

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


include w ins chart

theorem still (bank : c.Census s) (walls : TipWalls s)
    (rb : c.real d.bud = false) (rt : c.real d.tip = false)
    (i : V) (real : c.real i = true) :
    ∃ x, (Physical.patch d M p b x).1 = some i := by
  obtain ⟨x,hit⟩ := w.complete _ real
  have old : d.old x := by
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
  by_cases he : x = d.g
  · subst x
    exact ⟨d.bud,by rw [Physical.patch_bud,hit]⟩
  exact ⟨x,(retain old he).trans hit⟩

theorem patch (bank : c.Census s) (walls : TipWalls s)
    (rb : c.real d.bud = false) (rt : c.real d.tip = false) :
    Woods c t (Physical.patch d M p b) where
  unique := fun {_ _ _} => single w ins
  complete := still w ins chart bank walls rb rt
  paired := fun {_ _} e => ⟨(next_arc w ins chart e).1,(next_arc w ins chart e).2.1⟩
  rank := by obtain ⟨_,u,_,lt⟩ := ranked w ins chart; exact ⟨u,lt⟩
  labeled := fun {_ _} e => (next_arc w ins chart e).2.2
  dated := ranked w ins chart

end Woods
end GMP.Panels.Charted
