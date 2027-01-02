import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Ordered Pfaffian expansion over an arbitrary commutative ring, including
characteristic two. The contraction operator removes an entry with its
alternating sign. A rank-two change of the matrix inserts the product
of two contractions exactly once.
-/
set_option autoImplicit false
namespace NR15.Flag.Pf
open Finset

variable {K I : Type*} [CommRing K]

abbrev Form (I K : Type*) := List I → K

def front (i : I) (f : Form I K) : Form I K := fun l => f (i::l)

def c (u : I → K) (f : Form I K) : Form I K
  | [] => 0
  | i::l => u i * f l - c u (front i f) l

theorem c_add (u : I → K) (f g : Form I K) (l : List I) :
    c u (fun t => f t + g t) l = c u f l + c u g l := by
  induction l generalizing f g with
  | nil => simp [c]
  | cons i l ih =>
    erw [c,c,c,ih (front i f) (front i g)]
    ring

theorem c_sub (u : I → K) (f g : Form I K) (l : List I) :
    c u (fun t => f t - g t) l = c u f l - c u g l := by
  induction l generalizing f g with
  | nil => simp [c]
  | cons i l ih =>
    erw [c,c,c,ih (front i f) (front i g)]
    ring

theorem c_scale (u : I → K) (a : K) (f : Form I K) (l : List I) :
    c u (fun t => a*f t) l = a*c u f l := by
  induction l generalizing f with
  | nil => simp [c]
  | cons i l ih =>
    erw [c,c,ih (front i f)]
    ring

theorem c_zero (u : I → K) (l : List I) : c u (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change u i * 0 - c u (fun _ => 0) l = 0
    rw [ih,mul_zero,sub_zero]

theorem c_linear (u v w : I → K) (a b : K) (f : Form I K) (l : List I) :
    c (fun i => u i+a*v i-b*w i) f l = c u f l+a*c v f l-b*c w f l := by
  induction l generalizing f with
  | nil => simp [c]
  | cons i l ih =>
    rw [c,c,c,c,ih]
    ring

theorem front_c (i : I) (u : I → K) (f : Form I K) :
    front i (c u f) = (fun l => u i * f l - c u (front i f) l) := by
  funext l
  exact c.eq_2 ..

theorem double (u v : I → K) (f : Form I K) (i : I) (l : List I) :
    c u (c v f) (i::l) =
      u i*c v f l - v i*c u f l + c u (c v (front i f)) l := by
  rw [c,front_c,c_sub,c_scale]
  ring

theorem square (u : I → K) (f : Form I K) (l : List I) : c u (c u f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => rw [double,ih,sub_self,zero_add]

theorem anti (u v : I → K) (f : Form I K) (l : List I) :
    c u (c v f) l = - c v (c u f) l := by
  induction l generalizing f with
  | nil => simp [c]
  | cons i l ih =>
    rw [double,double,ih]
    ring

theorem commute (u v w : I → K) (f : Form I K) (l : List I) :
    c u (c v (c w f)) l = c w (c u (c v f)) l := by
  have eq : c v (c w f) = fun t => (-1)*c w (c v f) t := by
    funext t
    rw [anti v w,neg_one_mul]
  rw [eq,c_scale,anti u w,neg_one_mul,neg_neg]

def adjust (A : I → I → K) (u v : I → K) :=
  fun i j => A i j + u i*v j - v i*u j

def alter (u v : I → K) (f : Form I K) :=
  fun l => f l + c u (c v f) l

/-- Laplace expansion in the first entry, with the empty Pfaffian one. -/
structure Represents (A : I → I → K) (f : Form I K) : Prop where
  unit : f [] = 1
  laplace : ∀ i, front i f = c (A i) f

variable {A : I → I → K} {f : Form I K}

theorem Represents.adjust (h : Represents A f) (u v : I → K) :
    Represents (adjust A u v) (alter u v f) := by
  refine ⟨by simp [alter,c,h.unit],?_⟩
  intro i
  funext l
  have hu : c u (alter u v f) l = c u f l := by
    unfold alter
    rw [c_add,square,add_zero]
  have hv : c v (alter u v f) l = c v f l := by
    unfold alter
    rw [c_add,anti v u,show c v (c v f) = fun _ => 0 from funext (square v f),c_zero,neg_zero,add_zero]
  unfold Pf.adjust
  rw [c_linear,hu,hv]
  change f (i::l) + c u (c v f) (i::l) = _
  rw [double,h.laplace,commute]
  have hi : f (i::l) = c (A i) f l := congrFun (h.laplace i) l
  unfold alter
  rw [hi,c_add]
  ring

theorem Represents.pair (h : Represents A f) (i j : I) : f [i,j] = A i j := by
  change front i f [j] = _
  rw [h.laplace,c,c,h.unit,mul_one,sub_zero]

theorem Represents.four (h : Represents A f) (i j k m : I) :
    f [i,j,k,m] = A i j*A k m - A i k*A j m + A i m*A j k := by
  change front i f [j,k,m] = _
  rw [h.laplace,c,c,c,c]
  simp only [front,h.pair]
  ring

theorem Represents.prepend (h : Represents A f) (i j : I) (l : List I) :
    f (i::j::l) = A i j * f l - c (A i) (c (A j) f) l := by
  change front i f (j::l) = _
  rw [h.laplace,c,h.laplace]


/-- Ordered expansion with structural recursion on the available length. -/
def expand (A : I → I → K) : ℕ → Form I K
  | 0 => fun _ => 1
  | n+1 => fun
    | [] => 1
    | i::l => c (A i) (expand A n) l

theorem c_congr (u : I → K) (l : List I) (f g : Form I K)
    (eq : ∀ t : List I, t.length < l.length → f t = g t) : c u f l = c u g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [c,c,eq l (by simp)]
    rw [ih (front i f) (front i g)]
    exact fun t h => eq (i::t) (by simpa)

theorem stable {n m : ℕ} (l : List I) (x : l.length ≤ n) (y : l.length ≤ m) :
    expand A n l = expand A m l := by
  induction n generalizing m l with
  | zero =>
    have a : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    cases m <;> rfl
  | succ n ih =>
    cases l with
    | nil => cases m <;> rfl
    | cons i l =>
      simp only [List.length_cons] at x y
      cases m with
      | zero => omega
      | succ m =>
        change c (A i) (expand A n) l = c (A i) (expand A m) l
        exact c_congr _ _ _ _ fun t h => ih t (by omega) (by omega)

def pf (A : I → I → K) : Form I K := fun l => expand A l.length l

theorem pf_ok (A : I → I → K) : Represents A (pf A) := by
  refine ⟨rfl,?_⟩
  intro i
  funext l
  change c (A i) (expand A l.length) l = c (A i) (pf A) l
  exact c_congr _ _ _ _ fun t h => stable t h.le le_rfl

theorem Represents.unique (h : Represents A f) : f = pf A := by
  funext l
  suffices ∀ n, ∀ l : List I, l.length ≤ n → f l = pf A l from this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    have a : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    exact h.unit
  | succ n ih =>
    intro t ht
    cases t with
    | nil => exact h.unit
    | cons i t =>
      change front i f t = front i (pf A) t
      rw [h.laplace,(pf_ok A).laplace]
      exact c_congr _ _ _ _ fun v hv => ih _ (hv.le.trans (Nat.le_of_succ_le_succ ht))

end NR15.Flag.Pf
