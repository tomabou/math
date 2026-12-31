import Rank2.Internal.Pace

/-! Constant-size circuits on one or two ordered pairs of blocks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Frag

abbrev Box := Mat (Fin 2) (Fin 2)
abbrev Duo := Both Box Box
abbrev Pack := Both Duo Duo
abbrev TableW (m : ℕ) := Table (Fin m) (Table (Fin m) Box)
abbrev Expr (A : Wire) := Form A (Fin 2) (Fin 2)

namespace Boxes

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {X : A K} {M N D E : Mat2 K} {W : Cells m K}

def form (p : Code A Box) : Expr A := p.get
def box (p : Expr A) : Code A Box := .matrix p
def asc (p : Expr A) : Expr A := fun i j => if i = j then p (1-i) (1-j)
    else .sub (.lit false) (p i j)
def equal (p q : Expr A) : Code A Flag :=
  every fun i => every fun j => .isZero (.sub (p i j) (q i j))
def scalar (p : Expr A) : Code A Flag :=
  both (.isZero (p 0 1)) (both (.isZero (p 1 0)) (.isZero (.sub (p 1 1) (p 0 0))))

@[simp] theorem ev_form (p : Code A Box) (x : A K) : ev (form p) x = val p x := rfl
@[simp] theorem val_box (p : Expr A) (x : A K) : val (box p) x = ev p x := rfl

@[simp] theorem ev_asc (p : Expr A) (x : A K) : ev (asc p) x = (ev p x).adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ev,asc,Matrix.adjugate_fin_two]

@[simp] theorem val_equal (p q : Expr A) (x : A K) :
    val (equal p q) x = true ↔ ev p x = ev q x := by
  rw [equal,val_every]
  constructor
  · intro h
    ext i j
    have hh := (val_every ..).mp (h i) j
    rw [val_isZero,decide_eq_true_iff,val_sub,sub_eq_zero] at hh
    exact hh
  · intro h i
    rw [val_every]
    intro j
    rw [val_isZero,decide_eq_true_iff,val_sub,sub_eq_zero]
    exact congrFun (congrFun h i) j

@[simp] theorem val_scalar (p : Expr A) (x : A K) : val (scalar p) x = true ↔ Pure (ev p x) := by
  rw [scalar,val_both,val_both,val_isZero,val_isZero,val_isZero,val_sub,
    decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,sub_eq_zero,pure_iff]
  rfl

def NW : Expr Pack := form (.seq .fst .fst)
def NE : Expr Pack := form (.seq .fst .snd)
def SW : Expr Pack := form (.seq .snd .fst)
def SE : Expr Pack := form (.seq .snd .snd)

def norm : Code Pack Box := box (times (times (inverse NW) NE) (inverse SW))

theorem norm_eq (M N D E : Mat2 K) :
    val norm ((M,N),(D,E)) = normalize M N D := by
  rw [norm,val_box,ev_times,ev_times,ev_inverse,ev_inverse]; rfl

def aligned : Code Pack Flag :=
  both (scalar (times NE NW)) (scalar SW)
def proper : Code Pack Flag :=
  either (both (scalar NW) (scalar NE)) (equal NE (asc NW))
def color (u : Bool) : Code Pack Flag :=
  if u then opposite (both (scalar NW) (scalar NE)) else opposite (equal NE (asc NW))
def same : Code Pack Flag := equal NW SW
def twins : Code Pack Flag := both same (equal NE SE)
def orbit : Code Pack Flag := either twins (both (equal SW NE) (equal SE NW))
def spectrum : Code Pack Flag :=
  both (.isZero (.sub (.add (NW 0 0) (NW 1 1)) (.add (SW 0 0) (SE 0 0))))
    (.isZero (.sub (determinant NW) (.mul (SW 0 0) (SE 0 0))))

def row (W : Cells m K) (i j p q : Fin m) : Pack K := ((W i j,W j i),(W p q,W q p))

theorem aligned_eq (A : Mid m K) (k i : Fin m) (hi : Live A k i) :
    val aligned ((block A i k,block A k i),(block A i i,block A i i)) = true ↔
      Aligned A k i := by
  rw [aligned,val_both,val_scalar,val_scalar,ev_times]
  exact ⟨fun he => ⟨hi,he.1,he.2⟩,fun h => ⟨h.first,h.second⟩⟩

theorem proper_eq (M N D E : Mat2 K) :
    val proper ((M,N),(D,E)) = true ↔ Proper M N := by
  rw [proper,val_either,val_both,val_scalar,val_scalar,val_equal,ev_asc]; rfl

theorem color_eq (W : Cells m K) (u : Bool) (i j p q : Fin m) :
    val (color u) (row W i j p q) = true ↔ Color W u i j := by
  cases u
  · rw [color,ite_eq_right (by decide),val_opposite,val_equal,ev_asc]; rfl
  · rw [color,ite_eq_left rfl,val_opposite,val_both,val_scalar,val_scalar]; rfl

theorem same_eq (W : Cells m K) (i j p q : Fin m) :
    val same (row W i j p q) = true ↔ W i j = W p q := by rw [same,val_equal]; rfl

theorem twins_eq (W : Cells m K) (i j t : Fin m) :
    val twins (row W i t j t) = true ↔ Identical W i j t := by
  rw [twins,val_both,same_eq,val_equal]; rfl

theorem orbit_eq (W : Cells m K) (i j p q : Fin m) :
    val orbit (row W i j p q) = true ↔ Orbit W i j p q := by
  rw [orbit,val_either,twins,val_both,same_eq,val_equal,val_both,val_equal,val_equal]
  change ((W i j = W p q ∧ W j i = W q p) ∨ (W p q = W j i ∧ W q p = W i j)) ↔ _
  exact or_congr (and_congr eq_comm eq_comm) Iff.rfl

theorem spectrum_eq (W : Cells m K) (i j p q : Fin m) :
    val spectrum (row W i j p q) = true ↔ Spec W i j p q := by
  rw [spectrum,val_both,val_isZero,val_isZero,decide_eq_true_iff,decide_eq_true_iff,
    val_sub,val_sub,sub_eq_zero,sub_eq_zero,val_add,val_add,val_mul,val_determinant]
  change (W i j 0 0 + W i j 1 1 = diag (W p q) + diag (W q p) ∧
    (W i j).det = diag (W p q) * diag (W q p)) ↔ _
  rw [← Matrix.trace_fin_two]
  exact ⟨fun he => ⟨he.1,he.2⟩,fun he => ⟨Spectrum.trace he,Spectrum.det he⟩⟩

end Boxes
end Rank2.Internal.Star
