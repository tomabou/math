import Rank2.Forest.Scalar

/-! Straight-line programs for the block operations used in (13)–(15).
Arguments are scalar programs, so the bounds include their repeated reads. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.TwoCode
open Code Run Internal

abbrev VecP (A : Wire) := Fin 2 → Code A Scalar
abbrev MatP (A : Wire) := Fin 2 → VecP A

variable {A : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {w u w' u' : ℕ} {x : A K} {p q : VecP A} {D : MatP A}
    {a : Cov K} {v z : Vec K} {M : Box2 K}

def V (g : Gauge K) (p : VecP A) (x : A K) (v : Vec K) (w u : ℕ) : Prop :=
  ∀ i, Gives g (p i) x (v i ()) w u

def R (g : Gauge K) (p : VecP A) (x : A K) (a : Cov K) (w u : ℕ) : Prop :=
  ∀ i, Gives g (p i) x (a () i) w u

def Mat (g : Gauge K) (D : MatP A) (x : A K) (M : Box2 K) (w u : ℕ) : Prop :=
  ∀ i j, Gives g (D i j) x (M i j) w u

def dot (p q : VecP A) := Code.add (.mul (p 0) (q 0)) (.mul (p 1) (q 1))
def det (p q : VecP A) := Code.sub (.mul (p 0) (q 1)) (.mul (p 1) (q 0))
def apply2 (D : MatP A) (p : VecP A) : VecP A := fun i => dot (D i) p
def dir (p : VecP A) (D : MatP A) (q : VecP A) := det p (apply2 D q)
def amp (p : VecP A) (D : MatP A) (q : VecP A) := dot p (apply2 D q)
def ratio (p : VecP A) (D : MatP A) (q : VecP A) (E : MatP A) :=
  Code.divide (.sub (.lit false) (dir p D q)) (dir q E p)

theorem dot_gives (hp : R g p x a w u) (hq : V g q x v w' u') :
    Gives g (dot p q) x ((a*v) () ()) (2*(w+w')+3) (2*(u+u')+7) := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (((hp 0).mul (hq 0)).add ((hp 1).mul (hq 1))).weaken (by omega) (by omega)

theorem det_gives (hp : V g p x v w u) (hq : V g q x z w' u') :
    Gives g (det p q) x (wedge v z) (2*(w+w')+3) (2*(u+u')+7) := by
  rw [wedge_formula]
  exact (((hp 0).mul (hq 1)).sub ((hp 1).mul (hq 0))).weaken (by omega) (by omega)

theorem apply2_gives (hD : Mat g D x M w u) (hp : V g p x v w' u') :
    V g (apply2 D p) x (M*v) (2*(w+w')+3) (2*(u+u')+7) := by
  intro i
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (((hD i 0).mul (hp 0)).add ((hD i 1).mul (hp 1))).weaken (by omega) (by omega)

theorem dir_gives (hp : V g p x v w u) (hD : Mat g D x M w u) (hq : V g q x z w u) :
    Gives g (dir p D q) x (wedge v (M*z)) (10*w+9) (10*u+21) :=
  (det_gives hp (apply2_gives hD hq)).weaken (by omega) (by omega)

theorem amp_gives (hp : R g p x a w u) (hD : Mat g D x M w u) (hq : V g q x z w u) :
    Gives g (amp p D q) x ((a*M*z) () ()) (10*w+9) (10*u+21) := by
  rw [Matrix.mul_assoc]
  exact (dot_gives hp (apply2_gives hD hq)).weaken (by omega) (by omega)

variable {m : ℕ} {C : Mid m K} {b : Right m K} {i j : Fin m} {E : MatP A}

theorem orient_gives (hp : V g p x (col b i) w u) (hD : Mat g D x (block C i j) w u)
    (hq : V g q x (col b j) w u) :
    Gives g (dir p D q) x (orient C b i j) (10*w+9) (10*u+21) :=
  dir_gives hp hD hq

theorem ratio_gives {B : Support m} {T : Tree B}
    (hp : V g p x (col b (T.parent i)) w u)
    (hD : Mat g D x (block C (T.parent i) i) w u)
    (hq : V g q x (col b i) w u)
    (hE : Mat g E x (block C i (T.parent i)) w u) :
    Gives g (ratio p D q E) x (T.ratio C b i) (20*w+22) (20*u+49) := by
  have h := ((Gives.zero g x).sub (orient_gives hp hD hq)).divide (orient_gives hq hE hp)
  rw [zero_sub] at h
  exact h.weaken (by omega) (by omega)

/-- Computing the predicted row from its nonzero input and path product. -/
def perpP (p : VecP A) : VecP A :=
  fun i => if i = 0 then .sub (.lit false) (p 1) else p 0

def rowP (a : Code A Scalar) (p : VecP A) : VecP A := fun i => .mul a (perpP p i)

theorem perp_gives (hp : V g p x v w u) :
    R g (perpP p) x (perp v) (w+2) (u+5) := by
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have h := (Gives.zero g x).sub (hp 1)
    rw [zero_sub] at h
    exact h.weaken (by omega) (by omega)
  · exact (hp 0).weaken (by omega) (by omega)

theorem rowP_gives {α : Code A Scalar} {y : K} (hy : Gives g α x y w' u')
    (hp : V g p x v w u) :
    R g (rowP α p) x (y • perp v) (w'+w+3) (u'+u+7) := by
  intro i
  rw [Matrix.smul_apply,smul_eq_mul]
  exact (hy.mul (perp_gives hp i)).weaken (by omega) (by omega)

end Rank2.Forest.TwoCode
