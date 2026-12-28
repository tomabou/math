import GMP.Panels.GlyphInsert

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse

variable {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}

theorem tips (ok : valid A s t) : TipPaths t := by
  obtain ⟨_,tr⟩ := ok.1.2.2.2
  exact TipPaths.trace (setup_bank (by omega)) tr

theorem trace (run : Change.Lineage A s t p) : ∃ r, Charted (config A s) t p r := by
  induction run with
  | start => exact ⟨_, identity _ _⟩
  | plain prev ok old disc post ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r, h.stable rfl rfl disc.added⟩
  | both prev ok old disc post ih =>
    obtain ⟨r,h⟩ := ih
    exact h.insert disc.insertion (tips ok) old rfl rfl rfl
  | reuse prev ok old scan found diff post ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r, h.stable rfl rfl fun _ u => .inl u⟩
  | insert prev ok old scan found arm post ih =>
    obtain ⟨r,h⟩ := ih
    have bank : (config A s).Bank := setup_bank (by omega)
    exact h.insert (Physical.arm bank scan found arm) (tips ok) old rfl rfl rfl

end GMP.Panels.Charted
