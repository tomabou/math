import Rank2.Internal.Route
import Rank2.Internal.Tableau

/-! Width-two control for a chart. These are pure arithmetic
expressions. Every evaluation below is also subject to cap_meets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

abbrev Face (m : ℕ) := Mat (Ax m) (Ax m)

namespace Frag
open Surface Transfer

variable {A : Wire} {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {M : Surface m K} {x : A K} {z : K} {p : Code A Scalar}

abbrev Sheet (A : Wire) (m : ℕ) := Form A (Ax m) (Ax m)

def probe (p : Code A Scalar) : Form A (Fin 2) (Fin 2) := diag fun _ => p

theorem ev_probe (p : Code A Scalar) (x : A K) : ev (probe p) x = Site.probe (val p x) := by
  rw [probe,ev_diag,Site.probe]
  ext i j
  by_cases he : i = j <;> simp [he]

def little (W : Form A (Fin 2) (Fin 2)) (p : Code A Scalar) :=
  times (probe p) (inverse (minus identity (times W (probe p))))

theorem ev_little (W : Form A (Fin 2) (Fin 2)) (p : Code A Scalar) (x : A K) :
    ev (little W p) x = Site.little (ev W x) (val p x) := by
  rw [little,ev_times,ev_probe,ev_inverse,ev_minus,ev_identity,ev_times,ev_probe]
  rfl

namespace Sheet
variable {e : Sheet A m}

def view (p : Code A (Face m)) : Sheet A m := .get p
def panel (e : Sheet A m) : Tableau A m :=
  ⟨fun _ j => e none (.some j),fun i j => e (.some i) (.some j),fun i _ => e (.some i) none⟩
def pivot (e : Sheet A m) (r : Fin m) : Form A (Fin 2) (Fin 2) :=
  fun i j => e (vector r i) (vector r j)
def west (e : Sheet A m) (r : Fin m) : Form A (Ax m) (Fin 2) :=
  fun i j => e i (vector r j)
def north (e : Sheet A m) (r : Fin m) : Form A (Fin 2) (Ax m) :=
  fun i j => e (vector r i) j
def raised (e : Sheet A m) (r : Fin m) (p : Code A Scalar) : Sheet A m :=
  plus e (times (times (west e r) (little (pivot e r) p)) (north e r))

theorem ev_view {p : Code A (Face m)} (hp : val p x = (M : Matrix _ _ _)) :
    ev (view p) x = M := hp

theorem ev_panel (e : Sheet A m) (x : A K) :
    (panel e).Models x (Surface.lhs (ev e x)) (Surface.mid (ev e x)) (Surface.rhs (ev e x)) :=
  ⟨rfl,rfl,rfl⟩

theorem ev_raised (e : Sheet A m) (p : Code A Scalar) (r : Fin m) (x : A K) :
    ev (raised e r p) x = Surface.update (ev e x) r (val p x) := by
  rw [raised,ev_plus,ev_times,ev_times,ev_little]
  rfl

def wedgeF (e : Sheet A m) (i j : Fin m) : Code A Scalar :=
  let p := panel e
  let w := times (p.blockF i j) (p.colF j)
  .sub (.mul (p.colF i 0 ()) (w 1 ())) (.mul (p.colF i 1 ()) (w 0 ()))

theorem ev_wedgeF (e : Sheet A m) (i j : Fin m) (x : A K) :
    val (wedgeF e i j) x = Surface.interaction (ev e x) i j := by
  have hp := ev_panel e x
  dsimp only [wedgeF]
  rw [val_sub,val_mul,val_mul,← ev_apply,← ev_apply,← ev_apply,← ev_apply,
    ev_times,hp.block,hp.col,hp.col]
  rfl

def passF (e : Sheet A 3) : Code A Flag :=
  both (.isZero (e none none))
    (both (.isZero ((panel e).directF 2)) (.isZero ((panel e).mixedF 1 2)))

theorem passF_iff (e : Sheet A 3) (x : A K) :
    val (passF e) x = true ↔ Bridge.Pass (ev e x) := by
  have hp := ev_panel e x
  rw [passF,val_both,val_both,val_isZero,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,
    Tableau.mixedF,val_add,hp.direct,hp.hit,hp.hit]
  rfl

def passed : Code ChartPoly.Payload Flag :=
  passF (raised (view .snd) 0 .fst)

theorem passed_iff (L : Surface 3 K) (t : K) :
    val passed (t,L) = true ↔ Bridge.Pass (L.update 0 t) := by
  rw [passed,passF_iff,ev_raised]
  rfl

end Sheet
end Frag
end Rank2.Internal
