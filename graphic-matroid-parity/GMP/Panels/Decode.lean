import GMP.Panels.HarmonicRecover
import GMP.Local.Weights
import GMP.Trail.Terminal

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

open Harmonic Matrix

variable {b₀ c₀ : Bit}


/-- Original positions of the chosen pairs in a (possibly proper) cut. -/
noncomputable def cluster (i : ℕ) (Q : UMP.Selection m) :=
  h.original (Q ∩ h.pairs i)

/-- The original part of the full cofactor. -/
noncomputable def beta (i : ℕ) (Q : UMP.Selection m) :=
  h.majorPart (h.weight i Q)

/-- Row or column appended to the small fundamental matrix. -/
noncomputable def edgeBit (i : ℕ) (x : Node n m) : Bit := if h.EndOutside x i then 1 else 0

def Within (i : ℕ) (Q : UMP.Selection m) (C : SignalSpace n m) : Prop :=
  ∀ x, C x ≠ 0 → x ∈ h.cluster i Q

/-- Null equations of the bordered local matrix, in the original labels. -/
structure Decoded (i : ℕ) (Q : UMP.Selection m) (C : SignalSpace n m) (a : Bit) : Prop where
  supported : h.Within i Q C
  last : h.edgeBit i ⬝ᵥ C = 0
  rows : ∀ x ∈ h.cluster i Q, (h.K0 *ᵥ C) x = a * h.edgeBit i x

theorem beta_within (hi : h.family.keep k i) (Q : UMP.Selection m) : h.Within i Q (h.beta i Q) :=
  fun _ nz => h.major_inside hi.1 (h.weight_inside i Q) nz

theorem cluster_mem (hi : h.family.keep k i) (m : x ∈ h.cluster i Q) :
    x ∈ h.zone i Q ∧ h.major x := by
  obtain ⟨p,mp,b,rfl⟩ := h.original_iff.mp m
  exact ⟨mem_inter.mpr ⟨(h.endpoint hi.1 p b).mp (mem_inter.mp mp).2,
    h.surface_real.mpr (mem_inter.mp mp).1⟩,trivial⟩

theorem cluster_major (hi : h.family.keep k i) (m : x ∈ h.zone i Q)
    (major : h.major x) : x ∈ h.cluster i Q := by
  rcases h.surface_iff.mp (mem_inter.mp m).2 with ⟨p,mp,b,rfl⟩|aux
  · exact h.original_real.mpr (mem_inter.mpr ⟨mp,(h.endpoint hi.1 p b).mpr (mem_inter.mp m).1⟩)
  exact (h.major_dummy aux major).elim

end GMP.Panels.FrozenChart

