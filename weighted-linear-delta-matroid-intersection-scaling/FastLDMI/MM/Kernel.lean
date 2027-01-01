import FastLDMI.MM.Program

/-!
Recursive bilinear matrix multiplication. All references to a product
computed below this node go through the table of children. The tag and
width fields come from the stack computed by `Dimensions.build`.
-/

namespace FastLDMI.MM

abbrev Task (F : Type) (a b c r h : Nat) :=
  Stack a b c h × Tables F a b c r × Inputs F (a^h) (b^h) (c^h)

abbrev Collect (F : Type) (a b c r h : Nat) :=
  Stack a b c (h+1) × Tensor F r a b × Tensor F r (a^h) (b^h)

namespace Program

variable {F A : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
variable {a b c r h : Nat}

/-- Form one of the two inputs for one subproduct. A scalar entry is a
double sum. `up` crosses one enclosing loop. -/
def form (m : Program F A (Bound (a^h))) (n : Program F A (Bound (b^h)))
    (w : Program F A (Tensor F r a b)) (x : Program F A (Mat F (a^(h+1)) (b^(h+1))))
    (t : Program F A (Fin r)) : Program F A (Mat F (a^h) (b^h)) :=
  tab2 m n <| sum2 (extent a) (extent b) <|
    mul (w.up.up.up.up.coef t.up.up.up.up snd.up snd)
        (x.up.up.up.up.cell (digit snd.up.up.up snd.up) (digit snd.up.up snd))

/-- Pass the smaller size frame and the coefficient reference, and
materialize both input arrays of child `t`. -/
def prepare (a b c r h : Nat) :
    Program F (Task F a b c r (h+1) × Fin r) (Task F a b c r h) :=
  let u : Program F (Task F a b c r (h+1) × Fin r) (Task F a b c r (h+1)) := fst
  let s := u.left.prev
  let w := u.right.left
  let x := u.right.right.left
  let y := u.right.right.right
  pair s <| pair w <| pair (form s.rows s.mid w.left x snd)
                          (form s.mid s.cols w.right.left y snd)

/-- Read the previously stored child matrices. For a response cell, the
high digits are read indices in the smaller blocks and the low digits
index the fixed output coefficients. -/
def collect (a b c r h : Nat) :
    Program F (Collect F a b c r h) (Mat F (a^(h+1)) (b^(h+1))) :=
  let u : Program F (Collect F a b c r h) (Collect F a b c r h) := arg
  let w := u.right.left
  let z := u.right.right
  tab2 u.left.rows u.left.cols <| sum (extent r) <|
    mul (z.up.up.up.coef snd (hi snd.up.up) (hi snd.up))
        (w.up.up.up.coef snd (lo snd.up.up) (lo snd.up))

/-- Exactly one multiplication of scalar entries in the base case. -/
def leaf (a b c r : Nat) : Program F (Task F a b c r 0) (Mat F (a^0) (b^0)) :=
  let u : Program F (Task F a b c r 0) (Task F a b c r 0) := arg
  let x := u.right.right.left
  let y := u.right.right.right
  let s := u.left
  tab2 s.rows s.cols <|
    mul (x.up.up.cell snd.up s.tip.up.up) (y.up.up.cell s.tip.up.up snd)

/-- Apply a fixed recursive body to every pair of prepared inputs. -/
def node (child : Program F (Task F a b c r h) (Mat F (a^h) (b^h))) :
    Program F (Task F a b c r (h+1)) (Mat F (a^(h+1)) (b^(h+1))) :=
  let u : Program F (Task F a b c r (h+1)) (Task F a b c r (h+1)) := arg
  let z := tab (extent r) ((prepare a b c r h).pipe child)
  (pair u.left (pair u.right.left.right.right z)).pipe (collect a b c r h)

/-- Recursive syntax indexed by the actual height of the size stack. -/
def power (a b c r : Nat) : (h : Nat) →
    Program F (Task F a b c r h) (Mat F (a^h) (b^h))
  | 0 => leaf a b c r
  | h+1 => node (power a b c r h)

end Program
end FastLDMI.MM
