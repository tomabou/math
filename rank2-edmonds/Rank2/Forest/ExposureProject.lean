import Rank2.Forest.ExposureRemainder

/-! The two terminal projections of the error are also among the
protected slots. At an isolated vertex, both projections already
vanish on every regular specialization, including formal ones. -/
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

theorem Mature.fork (h : Mature a₀ C₀ b₀ a C b)
    (hf : Fork (Rect.normal a₀ C₀ b₀) x u r) :
    Fork (Rect.normal a C b) x u r :=
  ⟨h.edge hf.left,h.edge hf.right,h.defect hf.large,h.defect hf.small⟩

theorem Mature.arc (h : Mature a₀ C₀ b₀ a C b)
    (he : Edge (Rect.normal a₀ C₀ b₀) x r) (hn : ¬FitsCells (Rect.normal a₀ C₀ b₀) x r u t) :
    ¬FitsCells (Rect.normal a C b) x r u t := by
  intro hh
  let b := h.base
  let e := h.plateau
  have he' := h.edge he
  obtain ⟨p,q⟩ := (fits_iff e.local_ e.active he').mp hh
  have hr := (system b.local_ b.active).symm he
  exact hn ((fits_iff b.local_ b.active he).mpr
    ⟨h.keeps.reflected (pivot b.local_ b.active he) p,
      h.keeps.reflected (pivot b.local_ b.active hr) q⟩)

theorem Still.into (h : Still a C b)
    (e : Isolated (Rect.normal a C b) x r u t) :
    core a C b x r u t * col b t = 0 := by
  have hp := pivot h.local_ h.active e.xp
  have hh : hit a C b x r ≠ 0 := by rw [h.hit]; exact e.xp
  have he := unframe_fault (u := u) (t := t) (h.local_.framed h.active) rfl rfl rfl rfl hh
  rw [he.core_eq hp,Matrix.smul_mul,h.left_zero e he,smul_zero]

theorem Still.from_ (h : Still a C b)
    (e : Isolated (Rect.normal a C b) x r u t) :
    row a t * core a C b r x t u = 0 := by
  have hp := pivot h.local_ h.active ((system h.local_ h.active).symm e.xp)
  have hh : hit a C b r x ≠ 0 :=
    hit_reverse h.local_ h.active rfl rfl (by rw [h.hit]; exact e.xp)
  have he := unframe_fault (u := t) (t := u) (h.local_.framed h.active) rfl rfl rfl rfl hh
  rw [he.core_eq hp,Matrix.mul_smul,h.right_zero e he,smul_zero]

variable {f : K →+* L} {V : Mid m L} {z : Fin m → L}

theorem Mature.enter (h : Mature a₀ C₀ b₀ a C b)
    (e : Isolated (Rect.normal a C b) x r u t)
    (hr : Resolves (C₀.map f) (scales z) V) :
    let A := moveL (C₀.map f) V (a₀.map f)
    let D := advance (C₀.map f) V
    let B := moveR (C₀.map f) V (b₀.map f)
    core A D B x r u t * col B t = 0 := by
  ext p q
  by_contra hn
  have he := h.stays f (s := .enter x r u t p) hr hn
  exact he (congrFun (congrFun (h.plateau.still.into e) p) ())

theorem Mature.leave (h : Mature a₀ C₀ b₀ a C b)
    (e : Isolated (Rect.normal a C b) x r u t)
    (hr : Resolves (C₀.map f) (scales z) V) :
    let A := moveL (C₀.map f) V (a₀.map f)
    let D := advance (C₀.map f) V
    let B := moveR (C₀.map f) V (b₀.map f)
    row A t * core A D B r x t u = 0 := by
  ext p q
  by_contra hn
  have he := h.stays f (s := .leave r x t u q) hr hn
  exact he (congrFun (congrFun (h.plateau.still.from_ e) ()) q)

end Rank2.Expose

