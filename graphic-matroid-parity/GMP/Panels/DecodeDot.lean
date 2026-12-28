import GMP.Panels.DecodeEscape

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


theorem extend_edge (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (whereIs : ∀ x, h.majorPart C x ≠ 0 → x ∈ h.members i) :
    h.extendMajor run C (h.bud i) = h.edgeBit i ⬝ᵥ h.majorPart C := by
  unfold extendMajor dotProduct
  apply sum_congr rfl
  intro x _
  by_cases off : h.majorPart C x = 0
  · simp [off]
  have major : h.major x := by
    by_contra no
    exact off (ite_eq_right no)
  rw [standing,dite_eq_left major,h.edge_reply run hi (whereIs _ off) major (h.waveform run major)]

theorem zero_edge (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (inside : h.InsideSignal i Q C) (kill : h.Killed C) :
    h.edgeBit i ⬝ᵥ h.majorPart C = 0 := by
  have whereIs : ∀ x, h.majorPart C x ≠ 0 → x ∈ h.members i :=
    fun _ nz => (mem_inter.mp (h.cluster_mem hi (h.major_inside hi.1 inside nz)).1).1
  rw [← h.extend_edge run hi whereIs]
  have off := h.quiet_bud (h.difference_live run (h.carrier_inside inside))
    (h.difference_killed run kill) (h.difference_major run C) (h.split hi.1).1
  change C (h.bud i) - h.extendMajor run C (h.bud i) = 0 at off
  rw [← sub_eq_zero.mp off]
  by_contra nz
  exact (h.split hi.1).2.2 (mem_inter.mp (inside _ nz)).1

theorem beta_edge (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (Q : UMP.Selection m) : h.edgeBit i ⬝ᵥ h.beta i Q = 0 :=
  h.zero_edge run hi (h.weight_inside i Q) (h.kill_weight hi Q)

end GMP.Panels.FrozenChart

