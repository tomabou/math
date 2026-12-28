import GMP.Correction.Axis

/-!
# Replay of a chronological sequence of two-by-two pivots

The extra rows and columns of the small matrix are elementary
profiles, not all pairs of profile codes. A position needs only
sums of a constant number of those rows or columns.
-/

namespace GMP.Near.Replay

open GMP.Queries.Digit UMP.Root.UnitStep

abbrev Grid := ℕ → ℕ → Bit
abbrev Two := Bit × Bit
abbrev Four := Two × Two

def loss (p : Four) (x y : Two) : Bit :=
  let d := p.1.1 * p.2.2 - p.1.2 * p.2.1
  (y.1 * p.2.2 - p.1.2 * y.2) / d * x.1 +
    (p.1.1 * y.2 - y.1 * p.2.1) / d * x.2

theorem loss_update {J : Type} (p : Pivot J Bit) (u : J → Bit) (w : J) :
    p.update u w = u w - loss ((p.v p.e,p.v p.f),p.w p.e,p.w p.f)
      (u p.e,u p.f) (p.v w,p.w w) := by
  exact GMP.Queries.Channels.removed p u w

theorem at_left (p : Four) (x y z : Two) :
    loss p (x.1+y.1,x.2+y.2) z = loss p x z + loss p y z := by
  unfold loss
  ring

theorem at_right (p : Four) (x y z : Two) :
    loss p z (x.1+y.1,x.2+y.2) = loss p z x + loss p z y := by
  unfold loss
  ring

def core (A : Grid) (k : ℕ) : Four :=
  ((A k k,A k (k+1)),A (k+1) k,A (k+1) (k+1))

def left (A : Grid) (k i : ℕ) := (A i k,A i (k+1))
def right (A : Grid) (k j : ℕ) := (A k j,A (k+1) j)

def step (A : Grid) (k : ℕ) : Grid :=
  fun i j => A i j - loss (core A k) (left A k i) (right A k j)

def line (A : Grid) (i : ℕ) (ys : List ℕ) := (ys.map (A i)).sum
def eval (A : Grid) (xs ys : List ℕ) := (xs.map (fun i => line A i ys)).sum

variable {A : Grid} {k i j : ℕ} {xs ys : List ℕ}

@[simp] theorem singleton : eval A [i] [j] = A i j := by simp [eval,line]

theorem line_step : line (step A k) i ys = line A i ys -
    loss (core A k) (left A k i) (line A k ys,line A (k+1) ys) := by
  induction ys with
  | nil => simp [line,loss]
  | cons y ys ih =>
    simp only [line,List.map_cons,List.sum_cons] at *
    rw [ih,at_right _ (A k y,A (k+1) y)
      ((ys.map (A k)).sum,(ys.map (A (k+1))).sum)]
    simp only [step,right]
    abel

theorem eval_step : eval (step A k) xs ys = eval A xs ys - loss (core A k)
    (eval A xs [k],eval A xs [k+1]) (eval A [k] ys,eval A [k+1] ys) := by
  induction xs with
  | nil => simp [eval,loss]
  | cons x xs ih =>
    have add (A : Grid) (z) : eval A (x::xs) z = line A x z + eval A xs z := rfl
    rw [add,add A ys,ih,line_step,add A,add A,at_left _
      (line A x [k],line A x [k+1]) (eval A xs [k],eval A xs [k+1])]
    have single (u : ℕ) : eval A [u] ys = line A u ys := by simp [eval]
    have one (u : ℕ) : line A x [u] = A x u := by simp [line]
    simp only [single,one,left]
    abel

def replay (A : Grid) : ℕ → Grid
  | 0 => A
  | j+1 => step (replay A j) (2*j)

end GMP.Near.Replay

/-!
# The interpolation property

An arbitrary code may be used for each side. It need only give the
right initial values against the opposing pivots. The replayed
table then supplies the correction at every surviving pair, even
when two positions use identical codes or a code repeats a term.
-/

namespace GMP.Near.Replay

open GMP.Queries.Digit

structure Path (J : Type) where
  top : ℕ → Fin 2 → J
  bottom : ℕ → Fin 2 → J
  upper : ℕ → J → Prop
  lower : ℕ → J → Prop
  value : ℕ → J → J → Bit

variable {J : Type} {h : Path J} {t i : ℕ} {A : Grid}
  {x y : J} {xs ys : List ℕ} {a b : Fin 2}

def Path.patch (h : Path J) (i : ℕ) : Four :=
  ((h.value i (h.top i 0) (h.bottom i 0),h.value i (h.top i 0) (h.bottom i 1)),
    h.value i (h.top i 1) (h.bottom i 0),h.value i (h.top i 1) (h.bottom i 1))

structure Walk (h : Path J) (t : ℕ) : Prop where
  left : ∀ i < t, ∀ x, h.upper (i+1) x → h.upper i x
  right : ∀ i < t, ∀ y, h.lower (i+1) y → h.lower i y
  take : ∀ i < t, ∀ a, h.upper i (h.top i a)
  give : ∀ i < t, ∀ b, h.lower i (h.bottom i b)
  move : ∀ i < t, ∀ x, h.upper (i+1) x → ∀ y, h.lower (i+1) y →
    h.value (i+1) x y = h.value i x y - loss (h.patch i)
      (h.value i x (h.bottom i 0),h.value i x (h.bottom i 1))
      (h.value i (h.top i 0) y,h.value i (h.top i 1) y)

def slot (j : ℕ) (a : Fin 2) := 2*j+a.val

def Initial (h : Path J) (t : ℕ) (A : Grid) :=
  ∀ i < t, ∀ a, ∀ j < t, ∀ b, A (slot i a) (slot j b) = h.value 0 (h.top i a) (h.bottom j b)

def Upper (h : Path J) (t : ℕ) (A : Grid) (x : J) (xs : List ℕ) :=
  ∀ i < t, ∀ b, eval A xs [slot i b] = h.value 0 x (h.bottom i b)

def Lower (h : Path J) (t : ℕ) (A : Grid) (y : J) (ys : List ℕ) :=
  ∀ i < t, ∀ a, eval A [slot i a] ys = h.value 0 (h.top i a) y

theorem Initial.top (init : Initial h t A) (hi : i < t) (a : Fin 2) :
    Upper h t A (h.top i a) [slot i a] := by
  intro j hj b
  rw [singleton,init i hi a j hj b]

theorem Initial.bottom (init : Initial h t A) (hi : i < t) (b : Fin 2) :
    Lower h t A (h.bottom i b) [slot i b] := by
  intro j hj a
  rw [singleton,init j hj a i hi b]

def Correct (h : Path J) (t : ℕ) (A : Grid) (i : ℕ) :=
  ∀ x xs, h.upper i x → Upper h t A x xs →
  ∀ y ys, h.lower i y → Lower h t A y ys →
    h.value i x y = h.value 0 x y - eval A xs ys + eval (replay A i) xs ys

theorem Correct.column (c : Correct h t A i) (w : Walk h t) (init : Initial h t A)
    (hi : i < t) (on : h.upper i x) (u : Upper h t A x xs) (b : Fin 2) :
    h.value i x (h.bottom i b) = eval (replay A i) xs [slot i b] := by
  rw [c _ _ on u _ _ (w.give _ hi b) (init.bottom hi b),u _ hi b,sub_self,zero_add]

theorem Correct.row (c : Correct h t A i) (w : Walk h t) (init : Initial h t A)
    (hi : i < t) (on : h.lower i y) (u : Lower h t A y ys) (a : Fin 2) :
    h.value i (h.top i a) y = eval (replay A i) [slot i a] ys := by
  rw [c _ _ (w.take _ hi a) (init.top hi a) _ _ on u,u _ hi a,sub_self,zero_add]

theorem Correct.corner (c : Correct h t A i) (w : Walk h t) (init : Initial h t A)
    (hi : i < t) : h.patch i = core (replay A i) (2*i) := by
  have key (a b : Fin 2) : h.value i (h.top i a) (h.bottom i b) =
      replay A i (slot i a) (slot i b) := by
    rw [c.column w init hi (w.take _ hi a) (init.top hi a),singleton]
  rw [Path.patch,key,key,key,key]
  rfl

theorem correct (w : Walk h t) (init : Initial h t A) (hi : i ≤ t) :
    Correct h t A i := by
  induction i with
  | zero =>
    intro x xs _ _ y ys _ _
    rw [replay,sub_add_cancel]
  | succ i ih =>
    have c := ih (Nat.le_of_succ_le hi)
    intro x xs hx u y ys hy v
    have one := w.left i hi x hx
    have two := w.right i hi y hy
    rw [w.move _ hi _ hx _ hy,c.corner w init hi,c _ _ one u _ _ two v,
      c.column w init hi one u,c.column w init hi one u,
      c.row w init hi two v,c.row w init hi two v,replay,eval_step,add_sub_assoc]
    rfl

theorem answer (w : Walk h t) (init : Initial h t A) (hx : h.upper t x)
    (u : Upper h t A x xs) (hy : h.lower t y) (v : Lower h t A y ys)
    (z : eval A xs ys = 0) :
    h.value t x y = h.value 0 x y + eval (replay A t) xs ys := by
  rw [correct w init (le_refl t) _ _ hx u _ _ hy v,z,sub_zero]

end GMP.Near.Replay
