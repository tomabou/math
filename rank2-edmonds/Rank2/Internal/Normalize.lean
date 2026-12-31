import Rank2.Internal.Level
import Rank2.Internal.Yields

/-! Executable normalization and the diagonal defect. The value of a
division uses the totalized field convention at zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Frag.Tableau
open Bundle

variable {A : Wire} {m k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {x : A K} {e : Tableau A m}

def axesF (e : Tableau A m) (i : Fin m) : Form A (Fin 2) (Fin 2) := fun p q =>
  if q = 0 then e.rhs (i,p) () else
    .cond (.isZero (e.rhs (i,0) ()))
      (if p = 0 then .divide (.lit true) (e.lhs () (i,0)) else .lit false)
      (if p = 0 then .lit false else .divide (.lit true) (e.lhs () (i,1)))

def coordsF (e : Tableau A m) (i : Fin m) : Form A (Fin 2) (Fin 2) := fun p q =>
  if p = 0 then
    .cond (.isZero (e.rhs (i,0) ()))
      (if q = 0 then .lit false else .divide (.lit true) (e.rhs (i,1) ()))
      (if q = 0 then .divide (.lit true) (e.rhs (i,0) ()) else .lit false)
  else e.lhs () (i,q)

def normalF (e : Tableau A m) (i j : Fin m) :=
  times (times (e.coordsF i) (e.blockF i j)) (e.axesF j)

def deltaF (e : Tableau A m) (i : Fin m) : Code A Scalar :=
  .sub (e.normalF i i 1 1) (e.normalF i i 0 0)

def defectF (e : Tableau A m) (i j : Fin m) : Code A Scalar :=
  .sub (e.normalF i j 1 1) (.add (e.normalF j i 0 0) (e.deltaF i))

theorem Models.l (he : e.Models x a C b) (i : Line m) :
    val (e.lhs () i) x = a () i := by rw [← ev_apply,he.lhs]

theorem Models.r (he : e.Models x a C b) (i : Line m) :
    val (e.rhs i ()) x = b i () := by rw [← ev_apply,he.rhs]

theorem Models.axes (he : e.Models x a C b) (i : Fin m) :
    ev (e.axesF i) x = Internal.axes a b i := by
  ext p q
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [axesF,ev_apply,he.l,he.r,Internal.axes,hp,hq]

theorem Models.coords (he : e.Models x a C b) (i : Fin m) :
    ev (e.coordsF i) x = Internal.coords a b i := by
  ext p q
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [coordsF,ev_apply,he.l,he.r,Internal.coords,hp,hq]

theorem Models.normal (he : e.Models x a C b) (i j : Fin m) :
    ev (e.normalF i j) x = Rect.normal a C b i j := by
  rw [normalF,ev_times,ev_times,he.coords,he.block,he.axes]
  rfl

theorem Models.normalEntry (he : e.Models x a C b) (i j : Fin m) (p q : Fin 2) :
    val (e.normalF i j p q) x = Rect.normal a C b i j p q := by
  rw [← ev_apply,he.normal]

theorem Models.defect (he : e.Models x a C b) (i j : Fin m) :
    val (e.defectF i j) x = Internal.defect (Rect.normal a C b) i j := by
  simp only [defectF,deltaF,val_sub,val_add,he.normalEntry,Internal.defect,delta]

def inspect : Code (Instance 2) Flag :=
  .isZero ((extract .arg).defectF 0 1)

theorem inspect_iff (σ : Fin 2 → Fin m) :
    val inspect (subL σ a, subB σ C, subR σ b) = true ↔
      defect (Rect.normal a C b) (σ 0) (σ 1) = 0 := by
  have he := models_of (A := Instance 2) (p := .arg)
    (a := subL σ a) (C := subB σ C) (b := subR σ b)
    (x := ((subL σ a,subB σ C,subR σ b) : Instance 2 K)) rfl
  rw [inspect,val_isZero,he.defect,decide_eq_true_eq]
  rfl

end Rank2.Internal.Frag.Tableau

