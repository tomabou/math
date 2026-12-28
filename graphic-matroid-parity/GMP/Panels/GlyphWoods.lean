import GMP.Panels.GlyphAll

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


open GMP.Search.Ordered.Input UMP.HI.Reverse

variable {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}

theorem previous (ok : valid A s t) : (config A s).Census t ∧ TipWalls t := by
  obtain ⟨_,tr⟩ := ok.1.2.2.2
  have bank : (config A s).Bank := setup_bank (by omega)
  exact ⟨bank.census tr,TipWalls.trace bank tr⟩

theorem woods (run : Change.Lineage A s t p) : Woods (config A s) t p := by
  induction run with
  | start => exact seed _ _
  | plain prev ok old disc post ih => exact ih.stable (disc.plain old).mono
  | both prev ok old disc post ih =>
    exact ih.patch disc.insertion old (previous ok).1 (previous ok).2 rfl rfl
  | reuse prev ok old scan found diff post ih =>
    exact ih.stable (Physical.reuse old _ _ _ _).mono
  | insert prev ok old scan found arm post ih =>
    have bank : (config A s).Bank := setup_bank (by omega)
    exact ih.patch (Physical.arm bank scan found arm) old (previous ok).1 (previous ok).2 rfl rfl

end GMP.Panels.Charted

