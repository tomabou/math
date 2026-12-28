import GMP.Panels.GlyphIndependent

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


open GMP.Search.Ordered.Input UMP.HI.Reverse

theorem independent {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage A s t p) : Independent p := by
  induction run with
  | start => exact initial
  | plain prev ok old disc post ih => exact ih
  | both prev ok old disc post ih => exact ih.patch disc.insertion old
  | reuse prev ok old scan found diff post ih => exact ih
  | insert prev ok old scan found arm post ih =>
    have bank : (config A s).Bank := setup_bank (by omega)
    exact ih.patch (Physical.arm bank scan found arm) old

end GMP.Panels.Charted

