import Rank2.Internal.BranchGraph
import Rank2.Internal.Ready

/-! The fixed arity formula for a width-three boundary probe.
All coordinates of one two-by-two block are compared, in both
directions. Inverse scalars use the total field convention. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Gate
open Frag Bundle

variable {A : Wire} {K : Type} [Field K] [DecidableEq K] {m d h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}

abbrev PairForm (A : Wire) := Form A (Fin 2) (Fin 2)

def formF (R M N : PairForm A) : PairForm A :=
  let t := Code.divide (.lit true) (M 1 0)
  let p := Code.sub (R 0 0) (M 0 0)
  let k := Code.sub (N 1 1) (M 1 1)
  fun i j =>
    if i = 0 then
      if j = 0 then .add (N 0 0) (.mul (.mul p (N 1 0)) t)
      else .add (.sub (.add (N 0 1) (R 0 1)) (M 0 1)) (.mul (.mul p k) t)
    else
      if j = 0 then .mul (.mul (R 1 0) (N 1 0)) t
      else .add (R 1 1) (.mul (.mul (R 1 0) k) t)

theorem ev_formF (R M N : PairForm A) (x : A K) :
    ev (formF R M N) x = form (ev R x) (ev M x) (ev N x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ev,form,formF]

def equal (R M : PairForm A) : Code A Flag :=
  every (fun i => every (fun j => .isZero (.sub (R i j) (M i j))))

theorem ev_equal (R M : PairForm A) (x : A K) :
    val (equal R M) x = true ↔ ev R x = ev M x := by
  rw [equal,val_every]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hi := h i
    rw [val_every] at hi
    have hj := hi j
    rwa [val_isZero,val_sub,decide_eq_true_eq,sub_eq_zero] at hj
  · intro h i
    rw [val_every]
    intro j
    rw [val_isZero,val_sub,decide_eq_true_eq,sub_eq_zero]
    exact congrFun (congrFun h i) j

def direction (e : Tableau A m) (i z u v : Fin m) : Code A Flag :=
  equal (e.normalF u v) (formF (e.normalF u z) (e.normalF i z) (e.normalF i v))

theorem ev_direction {e : Tableau A m} {x : A K} (he : e.Models x a C b) (i z u v : Fin m) :
    val (direction e i z u v) x = true ↔
      Rect.normal a C b u v = form (Rect.normal a C b u z) (Rect.normal a C b i z)
        (Rect.normal a C b i v) := by
  rw [direction,ev_equal,ev_formF,he.normal,he.normal,he.normal,he.normal]

def probe : Code (Instance 4) Flag :=
  both (direction (Tableau.extract .arg) 0 1 2 3) (direction (Tableau.extract .arg) 1 0 3 2)

theorem ev_probe (σ : Fin 4 → Fin m) :
    val probe (subL σ a,subB σ C,subR σ b) = true ↔
      FitsCells (Rect.normal a C b) (σ 0) (σ 1) (σ 2) (σ 3) := by
  have he := Tableau.models_of (A := Instance 4) (p := .arg)
    (a := subL σ a) (C := subB σ C) (b := subR σ b)
    (x := ((subL σ a,subB σ C,subR σ b) : Instance 4 K)) rfl
  rw [probe,val_both,ev_direction he,ev_direction he,fits_cells]
  rfl

def edge : Code (Instance 2) Flag :=
  opposite (.isZero ((Tableau.extract .arg).normalF 0 1 1 0))

theorem ev_edge (σ : Fin 2 → Fin m) :
    val edge (subL σ a,subB σ C,subR σ b) = true ↔ Rect.normal a C b (σ 0) (σ 1) 1 0 ≠ 0 := by
  have he := Tableau.models_of (A := Instance 2) (p := .arg)
    (a := subL σ a) (C := subB σ C) (b := subR σ b)
    (x := ((subL σ a,subB σ C,subR σ b) : Instance 2 K)) rfl
  rw [edge,val_opposite,val_isZero,he.normalEntry,decide_eq_true_eq]
  rfl

end Rank2.Internal.Cut.Gate

