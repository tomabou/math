import GMP.Panels.DecodeTip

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


def Dipole (i : ℕ) (C : SignalSpace n m) (a : Bit) :=
  h.TipSignal C ∧ ∀ e ∈ t.dummy, face t C e.2 = a * atom (h.bud i) e.2

theorem dipole_read (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (mx : x ∈ h.members i) (major : h.major x) (D : h.Dipole i C c₀) :
    face t C x = c₀ * h.edgeBit i x := by
  let E := h.wave run major
  have w := h.waveform run major
  have bar : h.bud i ≠ x := fun e => (h.split hi.1).2.2 (e.symm ▸ mx)
  have off : ∑ z, E z * face t C z = 0 := by
    rw [Harmonic.symmetric]
    apply sum_eq_zero
    intro z _
    by_cases nz : C z = 0
    · exact mul_eq_zero_of_left nz _
    obtain ⟨e,me,rfl⟩ := D.1 z nz
    exact mul_eq_zero_of_right _ (h.reply_nil w me)
  have term (z : Node n m) :
      E z * face t C z = (if x = z then face t C x else 0) +
        if h.bud i = z then E (h.bud i) * c₀ else 0 := by
    by_cases eq : x = z
    · subst z
      simp [E,w.unit,bar]
    rw [ite_eq_right eq,zero_add]
    by_cases bud : h.bud i = z
    · subst z
      have one : face t C (h.bud i) = c₀ := by
        simpa [atom] using D.2 _ (h.split hi.1).1
      rw [one,ite_eq_left rfl]
    rw [ite_eq_right bud]
    by_cases nz : E z = 0
    · exact mul_eq_zero_of_left nz _
    obtain ⟨e,me,rfl|rfl⟩ := (w.pure _ nz).resolve_left (Ne.symm eq)
    · exact mul_eq_zero_of_right _ (h.tip_killed D.1 e me)
    rw [D.2 e me,atom,ite_eq_right bud,mul_zero,mul_zero]
  simp only [term,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte] at off
  rw [show E (h.bud i) = h.edgeBit i x from h.edge_reply run hi mx major w,mul_comm (h.edgeBit i x) c₀] at off
  exact (show ∀ a b : Bit, a+b=0 → a=b by decide) _ _ off

end GMP.Panels.FrozenChart
