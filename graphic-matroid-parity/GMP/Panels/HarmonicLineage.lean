import GMP.Panels.HarmonicWave
import GMP.Panels.CodeInside

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


open Harmonic

theorem lift_exists {state : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage G.matrix s state p) (valid : h.major x) :
    ∃ C, Wave state h.K0 x C := by
  have old : ∀ r (b : Bool), x ≠ inr (inr (r,b)) := by
    rintro r b rfl
    exact valid
  induction run with
  | start => exact ⟨_,atom_wave _ _⟩
  | plain prev ok chart disc post ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,e.stable rfl rfl⟩
  | both prev ok chart disc post ih =>
    obtain ⟨_,e⟩ := ih
    refine ⟨_,e.step disc.insertion (Charted.previous ok).2 ⟨old _ _,old _ _⟩ rfl⟩
  | reuse prev ok chart scan found diff post ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,e.stable rfl rfl⟩
  | insert prev ok chart scan found arm post ih =>
    obtain ⟨_,e⟩ := ih
    have bank : (config G.matrix s).Bank := setup_bank (by omega)
    refine ⟨_,e.step (Physical.arm bank scan found arm) (Charted.previous ok).2
      ⟨old _ _,old _ _⟩ rfl⟩

noncomputable def wave (run : Change.Lineage G.matrix s t h.code) (valid : h.major x) :=
  (h.lift_exists run valid).choose

theorem waveform (run : Change.Lineage G.matrix s t h.code) (valid : h.major x) :
    Wave t h.K0 x (h.wave run valid) := (h.lift_exists run valid).choose_spec

end GMP.Panels.FrozenChart

