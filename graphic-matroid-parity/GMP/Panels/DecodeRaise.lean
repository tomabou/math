import GMP.Panels.DecodeDipole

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


structure Raised (i : ℕ) (Q : UMP.Selection m) (C E : SignalSpace n m) : Prop where
  within : h.Within i Q C
  live : h.Carrier E
  kill : h.Killed E
  primary : h.majorPart E = C
  boundary : E (h.bud i) = 0
  quiet : ∀ x ∈ h.zone i Q, face t E x = 0

theorem retain_original (hi : h.family.keep k i) (inside : h.Within i Q C) :
    h.majorPart C = C := by
  funext x
  by_cases nz : C x = 0
  · simp [majorPart,nz]
  exact ite_eq_left (h.cluster_mem hi (inside _ nz)).2

theorem dipole_major (tips : h.TipSignal E) (valid : h.major x) : E x = 0 := by
  by_contra nz
  obtain ⟨e,me,rfl⟩ := tips x nz
  exact h.minor_tip me valid

theorem lift_major (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (inside : h.Within i Q C) (tips : h.TipSignal E) :
    h.majorPart (h.extendMajor run C + E) = C := by
  funext x
  rw [majorPart]
  split
  · next valid =>
    rw [Pi.add_apply,h.extend_cell run C valid,h.dipole_major tips valid,add_zero]
  next bad =>
    symm
    by_contra nz
    exact bad (h.cluster_mem hi (inside _ nz)).2

theorem lift_boundary (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (decoded : h.Decoded i Q C c₀) (tips : h.TipSignal E) :
    (h.extendMajor run C + E) (h.bud i) = 0 := by
  have zero := not_not.mp (mt (tips (h.bud i)) (h.tip_free_bud (h.split hi.1).1))
  have w (x) (nz : h.majorPart C x ≠ 0) : x ∈ h.members i := by
    rw [h.retain_original hi decoded.supported] at nz
    exact (mem_inter.mp (h.cluster_mem hi (decoded.supported x nz)).1).1
  rw [Pi.add_apply,h.extend_edge run hi w,h.retain_original hi decoded.supported,decoded.last,zero,add_zero]

end GMP.Panels.FrozenChart

