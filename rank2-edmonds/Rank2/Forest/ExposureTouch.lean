import Rank2.Forest.ExposureGain

/-! A crossing error at a minimal corner becomes a real adjacency
to the component after specializing the corner chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}

variable {a₀ : Left m K} {b₀ : Right m K} {C₀ : Mid m K}
    {E : Mat2 K}


open Rank2.Prime (Edge)
variable {W : Cells m K}

theorem Base.minor (h : Base a C b)
    (he : Edge (Rect.normal a C b) x r)
    (e : Corner (Rect.normal a C b) x r u t k l)
    (ht : ¬Edge (Rect.normal a C b) x t) : Minor a C b x r u t k l := by
  have hg : Good (Rect.normal a C b) := h.silent
  have htk : ¬Edge (Rect.normal a C b) t k :=
    fun e' => ht ((fits_edges e.kt he).mp (hg.reverse e')).2
  exact reveal (x := x) (r := r) (u := u) (t := t) (k := k) (l := l)
    h.local_ h.active h.zero rfl rfl rfl rfl rfl rfl he e.ku e.tl
    (not_not.mp htk) e.bad e.kt e.ul e.kl

theorem Corner.reverse (e : Corner W x r u t k l) (hg : Good W) :
    Corner W r x t u l k :=
  ⟨hg.reverse e.tl,hg.reverse e.ku,
   fun h => e.bad (fits_cells.mpr (fits_cells.mp h).symm),
   fits_cells.mpr (fits_cells.mp e.ul).symm,
   fits_cells.mpr (fits_cells.mp e.kt).symm,
   fits_cells.mpr (fits_cells.mp e.kl).symm⟩

theorem Mature.touch (h : Mature a₀ C₀ b₀ a C b)
    (he : Edge (Rect.normal a₀ C₀ b₀) x r)
    (e : Corner (Rect.normal a₀ C₀ b₀) x r u t k l) :
    Attached (Rect.normal a C b) x r u t ∧ ¬FitsCells (Rect.normal a C b) x r u t := by
  refine ⟨?_,h.arc he e.bad⟩
  by_cases ht : Edge (Rect.normal a₀ C₀ b₀) x t
  · by_cases hu : Edge (Rect.normal a₀ C₀ b₀) u r
    · exact Or.inr ⟨h.edge hu,h.edge ht⟩
    have hg : Good (Rect.normal a₀ C₀ b₀) := h.base.silent
    exact (h.visible (h.base.minor (hg.reverse he) (e.reverse hg)
      (fun h' => hu (hg.reverse h')))).reverse h.plateau.silent
  exact h.visible (h.base.minor he e ht)

end Rank2.Expose

