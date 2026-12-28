import GMP.Panels.DecodeKernel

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


noncomputable def sectionMark (i f : ℕ) (x y : Node n m) :=
  ∑ z ∈ h.members i, if h.level z = f then h.pathMark x z * glyph (h.code z) y else 0

theorem single_mark (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (Q : UMP.Selection m) (x y : Node n m) :
    h.projected i Q x * glyph (h.code x) y =
      ∑ j, h.beta i Q j *
        (if h.level x = h.target i Q then h.pathMark j x * glyph (h.code x) y else 0) := by
  by_cases off : glyph (h.code x) = 0
  · simp [off]
  by_cases eq : h.level x = h.target i Q
  · simp only [projected,eq,↓reduceIte]
    rw [h.recover run (h.carrier_weight _ _) (h.kill_weight hi _) off,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp [projected,eq]

theorem decode (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (Q : UMP.Selection m) (v : Node n m) :
    h.lifted i Q v =
      ∑ x ∈ h.cluster i Q, h.beta i Q x * h.sectionMark i (h.target i Q) x v := by
  have trim : h.lifted i Q v = ∑ x ∈ h.members i, h.projected i Q x * glyph (h.code x) v := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ away
    apply mul_eq_zero_of_left
    by_contra nz
    exact away (mem_inter.mp (h.projection nz).2.1).1
  rw [trim]
  simp only [h.single_mark run hi Q,sectionMark,mul_sum]
  rw [sum_comm]
  symm
  apply sum_subset (subset_univ _)
  intro x _ away
  have z := not_not.mp (mt (h.beta_within hi Q x) away)
  simp [z]

end GMP.Panels.FrozenChart

