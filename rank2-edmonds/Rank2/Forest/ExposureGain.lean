import Rank2.Forest.ExposureFar

/-! A small block of scalar choices realizes the required
growth or detects an asymmetry. -/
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


open Rank2.Prime (Edge H)
variable {W : Cells m K}

def Switch (W : Cells m K) (x u t : Fin m) :=
  (Edge W x t ∧ ¬Edge W u t) ∨ (Edge W u t ∧ ¬Edge W x t)

def Attached (W : Cells m K) (x r u t : Fin m) :=
  Edge W u t ∨ (Edge W u r ∧ Edge W x t)

theorem Mature.grow (h : Mature a₀ C₀ b₀ a C b)
    (hf : Fork (Rect.normal a₀ C₀ b₀) x u r)
    (hn : ¬FitsCells (Rect.normal a₀ C₀ b₀) x r u t)
    (hl : FitsCells (Rect.normal a₀ C₀ b₀) x r u l)
    (et : Edge (Rect.normal a₀ C₀ b₀) t l) :
    let W := Rect.normal a C b
    Switch W x u t ∨ Fork W x t r ∨ Fork W u t r := by
  let W := Rect.normal a C b
  have g : Good W := h.plateau.silent
  have e := h.fork hf
  have he := h.arc hf.left hn
  by_cases hx : Edge W x t
  · by_cases hu : Edge W u t
    · exact (he (g.fits e hx hu)).elim
    exact Or.inl (.inl ⟨hx,hu⟩)
  by_cases hu : Edge W u t
  · exact Or.inl (.inr ⟨hu,hx⟩)
  have hr : Edge W t r := by
    apply g.reverse
    by_contra h'
    exact hn (h.away ⟨e.left,e.right,not_not.mp hx,not_not.mp hu,not_not.mp h'⟩ hf.left et hl)
  right
  by_cases d : Internal.defect W x t = 0
  · by_cases d' : Internal.defect W t x = 0
    · by_cases f : Internal.defect W u t = 0
      · by_cases f' : Internal.defect W t u = 0
        · exact (he (h.plateau.stable.five e.large e.right e.left hr
            (not_not.mp hu) (not_not.mp hx) f f' d d')).elim
        · exact Or.inr (g.fork hr e.right f').swap
      · exact Or.inr (g.fork e.right hr f)
    · exact Or.inl (g.fork hr e.left d').swap
  · exact Or.inl (g.fork e.left hr d)

theorem Mature.visible (h : Mature a₀ C₀ b₀ a C b)
    (he : Minor a₀ C₀ b₀ x r u t k l) :
    Attached (Rect.normal a C b) x r u t := by
  obtain ⟨L,_,f,v,w,S,hr,hm⟩ := he
  have hh := h.stays f (s := .minor x r u t) hr (sub_ne_zero.mpr hm)
  unfold Attached Edge H
  rw [←h.plateau.hit,←h.plateau.hit,←h.plateau.hit]
  simp only [Slot.read,Plain.signal_hit] at hh
  by_cases e : hit a C b u t = 0
  · rw [e,zero_mul,zero_sub,neg_ne_zero,mul_ne_zero_iff] at hh
    exact Or.inr hh
  exact Or.inl e

theorem Attached.reverse (g : Good W) (he : Attached W r x t u) :
    Attached W x r u t :=
  he.imp g.reverse fun h => ⟨g.reverse h.2,g.reverse h.1⟩

end Rank2.Expose

