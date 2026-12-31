import Rank2.Forest.ExposureLocal

/-! The two local conclusions used by the forest growth algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


def Grow (W : Cells m K) :=
  ∀ ⦃x u r t l⦄, Fork W x u r → ¬FitsCells W x r u t → FitsCells W x r u l →
    Edge W t l → ¬Edge W x t → ¬Edge W u t → Fork W x t r ∨ Fork W u t r

def Open (W : Cells m K) :=
  ∀ ⦃x r u t k l⦄, Edge W x r → Edge W k u → Edge W t l →
    ¬FitsCells W x r u t → FitsCells W x r k t → FitsCells W x r u l →
    FitsCells W x r k l → Edge W u t ∨ (Edge W u r ∧ Edge W x t)

theorem Static.grow (h : Static a C b) : Grow (Rect.normal a C b) := by
  let W := Rect.normal a C b
  have hg : Good W := h.silent
  intro x u r t l hf hn hl et hx hu
  have hx' : H W x t = 0 := not_not.mp hx
  have hu' : H W u t = 0 := not_not.mp hu
  have er : Edge W t r := by
    apply hg.reverse
    by_contra e
    exact hn (h.still.collapse ⟨hf.left,hf.right,hx',hu',not_not.mp e⟩ et hl)
  by_cases d : defect W x t = 0
  · by_cases d' : defect W t x = 0
    · by_cases e : defect W u t = 0
      · by_cases e' : defect W t u = 0
        · exact (hn (h.stable.five hf.large hf.right hf.left er hu' hx' e e' d d')).elim
        · exact Or.inr (hg.fork er hf.right e').swap
      · exact Or.inr (hg.fork hf.right er e)
    · exact Or.inl (hg.fork er hf.left d').swap
  · exact Or.inl (hg.fork hf.left er d)

theorem Still.near (h : Still a C b)
    (he : Edge (Rect.normal a C b) x r)
    (hk : Edge (Rect.normal a C b) k u)
    (hl : Edge (Rect.normal a C b) t l)
    (hn : ¬FitsCells (Rect.normal a C b) x r u t)
    (hp : FitsCells (Rect.normal a C b) x r k t)
    (hq : FitsCells (Rect.normal a C b) x r u l)
    (hw : FitsCells (Rect.normal a C b) x r k l)
    (ht : ¬Edge (Rect.normal a C b) x t) :
    Edge (Rect.normal a C b) u t := by
  have hg : Good (Rect.normal a C b) := h.silent
  have htk : ¬Edge (Rect.normal a C b) t k :=
    fun e => ht ((fits_edges hp he).mp (hg.reverse e)).2
  have hm := reveal (x := x) (r := r) (u := u) (t := t) (k := k) (l := l)
    h.local_ h.active h.zero rfl rfl rfl rfl rfl rfl he hk hl (not_not.mp htk) hn hp hq hw
  obtain ⟨L,_,f,v,w,S,hr,hm⟩ := hm
  by_contra hu
  have h₁ := h.quiet f hr u t (by rw [h.hit]; exact not_not.mp hu)
  have h₂ := h.quiet f hr x t (by rw [h.hit]; exact not_not.mp ht)
  dsimp only at hm
  exact hm (by rw [h₁,h₂,zero_mul,mul_zero])

theorem Still.open_ (h : Still a C b) : Open (Rect.normal a C b) := by
  intro x r u t k l he hk hl hn hp hq hw
  have hg : Good (Rect.normal a C b) := h.silent
  by_cases ht : Edge (Rect.normal a C b) x t
  · by_cases hu : Edge (Rect.normal a C b) u r
    · exact Or.inr ⟨hu,ht⟩
    have hh := h.near (hg.reverse he) (hg.reverse hl) (hg.reverse hk)
      (fun e => hn (fits_cells.mpr (fits_cells.mp e).symm))
      (fits_cells.mpr (fits_cells.mp hq).symm) (fits_cells.mpr (fits_cells.mp hp).symm)
      (fits_cells.mpr (fits_cells.mp hw).symm) (fun e => hu (hg.reverse e))
    exact Or.inl (hg.reverse hh)
  exact Or.inl (h.near he hk hl hn hp hq hw ht)

end Rank2.Expose

