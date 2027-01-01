import FastLDMI.Scan.Code.Scalar
import FastLDMI.Scan.Collision

/-!
# Scalar costs of all contacts

A reference to the original table is retained. Access to a confirmed
direction takes two table entries. Even a test against a corrected
candidate therefore needs only a bounded number of field operations.
-/
open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Scan.Machine.Code
open Star
variable {V K A B : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m r z : ℕ}

def specify (g : A → B) {f : A → B} (p : Code d K n f) (h : ∀ x, f x = g x) :=
  p.asFunction (g := g) h

variable {s : A → State V K} {i j : A → V} {a : A → Option V}
  {e : A → Data V K} {l : A → K}

def cell (p : Code d K n e) (x : Code d K m i) (y : Code d K r j)
    {b : A → V} {t : ℕ} (w : Code d K t b) (q : Code d K z l) :=
  (p.entry x y).sub (q.mul (p.entry x w))

variable [Fintype V]

theorem col_cell (D : Data V K) (i j b : V) (a : K) :
    D.B j i - a * D.B j b = (D.B *ᵥ col i b a) j := by
  change _ = (D.B j) ⬝ᵥ col i b a
  rw [col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

def contact (p : Code d K n e) (q : Code d K m s) (h : Code d K r a) (t : Code d K z j) :=
  let src := (p.use .row).atIdx t
  let k := right d K A V
  let y := cell (p.first V) (t.first V) k ((q.first V).side k) ((q.first V).coeff k)
  specify (fun x => (s x).row (e x) (a x) (j x)) (h.option src y) fun x => by
    dsimp only [id]
    cases a x with
    | none => rfl
    | some i => exact col_cell _ _ _ _ _

def ratio (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) :=
  let b := q.tag x
  let u := q.parent x
  div (contact p q u x) (contact p q u b)

def trialCell (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) (t : Code d K z j) :=
  specify (fun u => ((e u).B *ᵥ (s u).trial (e u) (i u)) (j u))
    (cell p t x (q.tag x) (ratio p q x)) fun _ => col_cell _ _ _ _ _

def hit (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) (u : Code d K z a) :=
  specify (fun t => (s t).hit (e t) (i t) (a t))
    ((contact p q u x).sub ((ratio p q x).mul (contact p q u (q.tag x))))
    fun t => (State.trial_dot (e t) (s t) (i t) ((s t).row (e t) (a t))).symm

def outside (q : Code d K m s) (x : Code d K r i) (u : Code d K z a) :=
  let j := right d K A V
  let c := ((q.first V).tag j).neq ((q.tag x).first V)
  u.option (.atom (.slot true)) c

def clash (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) (u : Code d K z a) :=
  (q.rank u).pos.conj ((outside q x u).conj (hit p q x u).nz)

end FastLDMI.Scan.Machine.Code
