import GMP.Panels.DecodeRaise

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


theorem raise_charge (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (inside : h.Within i Q C) (E : SignalSpace n m) (x : Node n m) :
    face t (h.extendMajor run C + E) x = (h.K0 *ᵥ C) x + face t E x := by
  have sum (F G : SignalSpace n m) : face t (F+G) x = face t F x + face t G x := by
    simp only [face,Pi.add_apply,mul_add,sum_add_distrib]
  rw [sum,h.extend_reply,h.retain_original hi inside]

theorem minor_charge (minor : ¬h.major x) (C : SignalSpace n m) : (h.K0 *ᵥ C) x = 0 :=
  sum_eq_zero fun _ _ => mul_eq_zero_of_left (h.K0_minor minor _) _

theorem lift_kernel (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (decoded : h.Decoded i Q C c₀) : ∃ E, h.Raised i Q C E := by
  obtain ⟨E,d⟩ := h.dipole i c₀
  refine ⟨h.extendMajor run C + E,decoded.supported,?_,?_,
    h.lift_major run hi decoded.supported d.1,h.lift_boundary run hi decoded d.1,?_⟩
  · intro x nz
    by_cases off : E x = 0
    · rw [Pi.add_apply,off,add_zero] at nz
      exact h.extend_live run C x nz
    exact h.tip_live d.1 x off
  · intro e me
    rw [h.raise_charge run hi decoded.supported,h.minor_charge (h.minor_tip me),
      h.tip_killed d.1 e me,add_zero]
  intro x m
  rw [h.raise_charge run hi decoded.supported]
  by_cases major : h.major x
  · rw [decoded.rows _ (h.cluster_major hi m major),h.dipole_read run hi (mem_inter.mp m).1 major d,
      show ∀ a : Bit, a+a=0 by decide]
  rw [h.minor_charge major,zero_add]
  obtain ⟨e,me,rfl|rfl⟩ := (h.surface_iff.mp (mem_inter.mp m).2).resolve_left (by
    rintro ⟨_,_,_,rfl⟩
    exact major trivial)
  · exact h.tip_killed d.1 e me
  have no : h.bud i ≠ e.2 := fun eq => (h.split hi.1).2.2 (eq.symm ▸ (mem_inter.mp m).1)
  rw [d.2 e me,atom,ite_eq_right no,mul_zero]

end GMP.Panels.FrozenChart
