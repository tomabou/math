import GMP.Panels.GlyphHold

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


theorem Ascends.patch (prev : Ascends s p) (w : Woods c s p)
    (ins : Physical.Insertion c s t d b) (chart : Physical.Chart c M s p)
    (dummy : t.dummy = Insert.insert (d.tip,d.bud) s.dummy)
    (tips : TipPaths s) (bank : c.Census s) (walls : TipWalls s)
    (rb : c.real d.bud = false) (rt : c.real d.tip = false) :
    Ascends t (Physical.patch d M p b) := by
  intro L mono x j hit
  rcases Woods.arc ins chart hit with ⟨_,e⟩|⟨_,_,old,g,_,_⟩
  · obtain ⟨y,claim,le⟩ := prev L (previous_steps ins dummy tips L mono) x j e
    have keep := Woods.old_of_first ins chart bank walls rb rt (w.paired e).1 claim
    by_cases moved : y = d.g
    · subst y
      exact ⟨d.bud,by rw [Physical.patch_bud,claim],
        le.trans (step_up ins dummy L mono ins.ok.gone ins.ok.arc.symm)⟩
    exact ⟨y,(Woods.retain keep moved).trans claim,le⟩
  · obtain ⟨inside,adj⟩ := Woods.new_head ins chart hit old
    exact ⟨d.bud,by rw [Physical.patch_bud,g]; rfl,step_up ins dummy L mono inside adj⟩

open GMP.Search.Ordered.Input UMP.HI.Reverse

theorem ascends {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage A s t p) : Ascends t p := by
  induction run with
  | start => simp [Ascends,Physical.unit]
  | plain prev ok old disc post ih => exact ih.stable rfl rfl
  | both prev ok old disc post ih =>
    exact ih.patch (woods prev) disc.insertion old rfl (tips ok)
      (previous ok).1 (previous ok).2 rfl rfl
  | reuse prev ok old scan found diff post ih => exact ih.stable rfl rfl
  | insert prev ok old scan found arm post ih =>
    have bank : (config A s).Bank := setup_bank (by omega)
    exact ih.patch (woods prev) (Physical.arm bank scan found arm) old rfl
      (tips ok) (previous ok).1 (previous ok).2 rfl rfl

end GMP.Panels.Charted

