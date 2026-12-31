import Rank2.Internal.AtomInput

/-! A constant-size formula for the table seen from the universal
site. The two flags indicate which endpoint, if any, is that site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.RootCell
open Frag Boxes
open scoped Matrix

abbrev Sample := Both (Both Flag Flag) (Both Pack Scalar)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Cells m K} {i j k : Fin m}

def sample (W : Cells m K) (k i j : Fin m) : Sample K :=
  ((decide (i = k),decide (j = k)),((W i k,W j k),(W k j,W i j)),W k k 0 1)

def read : Code Sample Pack := .seq .snd .fst
def M : Expr Sample := form (.seq read (.seq .fst .fst))
def N : Expr Sample := form (.seq read (.seq .fst .snd))
def U : Expr Sample := form (.seq read (.seq .snd .fst))
def V : Expr Sample := form (.seq read (.seq .snd .snd))

def p (r : Expr Sample) : Expr Sample :=
  fun u v => if v = 0 then .lit (decide (u = 0)) else r u 0

def inF : Form Sample (Fin 2) Unit := fun i _ => .lit (decide (i = 0))
def outF : Form Sample Unit (Fin 2) := fun _ j => .lit (decide (j ≠ 0))

def rowF : Form Sample Unit (Fin 2) :=
  fun _ v => if v = 0 then U 0 0 else .sub (U 0 1) (.seq .snd .snd)
def colF : Form Sample (Fin 2) Unit := fun u _ => M u 1

def adjusted := minus (minus V (times inF rowF)) (times colF outF)

def scaleF (c : Code Sample Scalar) (A : Expr Sample) : Expr Sample :=
  fun i j => .mul c (A i j)

def rootF : Expr Sample :=
  scaleF (.divide (.lit true) (.mul (M 1 0) (N 1 0)))
    (times (times (asc (p M)) adjusted) (p N))

def zero : Expr Sample := fun _ _ => .lit false

def build : Code Sample Box :=
  .cond (.seq .fst .fst)
    (.cond (.seq .fst .snd) (box zero) (box identity))
    (.cond (.seq .fst .snd) (box identity) (box rootF))

theorem ev_p (r : Expr Sample) (x : Sample K) : ev (p r) x = base (ev r x) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [p,ev,base]

theorem ev_in (x : Sample K) : ev inF x = Cut.src := by
  ext u v; fin_cases u <;> rfl

theorem ev_out (x : Sample K) : ev outF x = Cut.snk := by
  ext u v; fin_cases v <;> rfl

theorem ev_row (hj : j ≠ k) : ev rowF (sample W k i j) = Star.f W k j := by
  rw [Star.f,ite_eq_right hj]
  ext u v; fin_cases v <;> rfl

theorem ev_col (hi : i ≠ k) : ev colF (sample W k i j) = Star.g W k i := by
  rw [Star.g,ite_eq_right hi]
  ext u v; fin_cases u <;> rfl

theorem ev_adjusted (hi : i ≠ k) (hj : j ≠ k) :
    ev adjusted (sample W k i j) = tuned W k i j := by
  rw [adjusted,ev_minus,ev_minus,ev_times,ev_times,ev_in,ev_out,ev_row hj,ev_col hi]
  rfl

theorem ev_scale (c : Code Sample Scalar) (A : Expr Sample) (x : Sample K) :
    ev (scaleF c A) x = val c x • ev A x := rfl

theorem ev_root (hi : i ≠ k) (hj : j ≠ k) :
    ev rootF (sample W k i j) = root W k i j := by
  rw [rootF,ev_scale,ev_times,ev_times,ev_asc,ev_p,ev_p,ev_adjusted hi hj,
    val_divide,val_lit,val_mul,ite_eq_left rfl,one_div]
  rfl

theorem ev_zero (x : Sample K) : ev zero x = 0 := rfl

theorem build_eq (W : Cells m K) (k i j : Fin m) :
    val build (sample W k i j) = table W k i j := by
  rw [build,val_cond,val_cond,val_cond,val_box,val_box,val_box,
    ev_zero,ev_identity,table]
  change (if decide (i = k) then (if decide (j = k) then 0 else 1) else
    if decide (j = k) then 1 else ev rootF (sample W k i j)) = _
  by_cases hi : i = k
  · simp [hi]
  by_cases hj : j = k
  · simp [hj,hi]
  simp [hi,hj,ev_root hi hj]

end Rank2.Internal.Star.RootCell
