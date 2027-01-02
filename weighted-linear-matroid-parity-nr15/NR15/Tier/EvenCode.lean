import NR15.Tier.TableSpec
import NR53.Problem

/-!
The source-free problem for O1. The first b pairs are the identity,
with the two rows of each pair consecutive. Both the input and the
separate test vector are built in rectangular linear time.
-/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53
variable {F : Type} [Field F]

def evenValue (x : Input F) (i j : ℕ) : F :=
  let b := black x
  let k := j - 2*b
  if j < 2*b then unit i j
  else if slot x k < b then unit i (2 * slot x k + 1)
  else if i % 2 = 0 then contact x (i/2) k else 0

def testValue (x : Input F) (j : ℕ) : F :=
  let b := black x
  let k := j - 2*b
  if j < 2*b then
    if white x then (if j % 2 = 0 then blackTest x (j/2) else 0) else 0
  else if white x then 0 else if slot x k < b then 0 else whiteTest x k

def even (x : Input F) : NR53.Input F :=
  ((2*black x, limit x), rectangle (2*black x) (2*limit x) (evenValue x),
    tab 0 (limit x) (price x))

def start (x : Input F) : Mem Bool :=
  tab false (limit x) (fun j => decide (j < black x))

def test (x : Input F) : Mem F :=
  tab 0 (2 * limit x) (testValue x)

def problem (x : Input F) : NR53.Input F × Mem Bool × Mem F :=
  (even x, start x, test x)

section Code
variable [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem fixed_evenValue :
    Fixed F (fun x : (Input F × ℕ) × ℕ => evenValue x.1.1 x.1.2 x.2) := by
  have v := Fixed.var (F := F) (X := (Input F × ℕ) × ℕ)
  have x := v.fst.fst
  have b := x.fst.fst
  have i := v.fst.snd
  have j := v.snd
  have u := (Fixed.num 2).times b
  have k := j.dec u
  have d := x.snd.fst.fst.get k
  have pr := Fixed.by_test ((i.rem (.num 2)).eq (.num 0))
    ((x.snd.fst.snd.get (i.quot (.num 2))).get k) (.lit 0)
  exact Fixed.by_test (j.lt u) (fixed_unit i j)
    (Fixed.by_test (d.lt b) (fixed_unit i (((Fixed.num 2).times d).inc (.num 1))) pr)

theorem fixed_testValue :
    Fixed F (fun x : Input F × ℕ => testValue x.1 x.2) := by
  have v := Fixed.var (F := F) (X := Input F × ℕ)
  have x := v.fst
  have b := x.fst.fst
  have w := x.fst.snd.snd
  have j := v.snd
  have u := (Fixed.num 2).times b
  have k := j.dec u
  have d := x.snd.fst.fst.get k
  have left := Fixed.by_test ((j.rem (.num 2)).eq (.num 0))
    (x.snd.snd.fst.get (j.quot (.num 2))) (.lit 0)
  have right := Fixed.by_test (d.lt b) (.lit 0) (x.snd.snd.snd.fst.get k)
  exact Fixed.by_test (j.lt u) (w.branch left (.lit 0)) (w.branch (.lit 0) right)

theorem paid_even (a : I → Input F) (h : Budget T)
    (room : ∀ i, ((rows (a i) : ℕ):ℝ) * (2 * (limit (a i) + 1 : ℕ) : ℕ) ≤ T i) :
    Paid F a (fun i => problem (a i)) T := by
  have x := Fixed.var (F := F) (X := Input F)
  have b := x.fst.fst
  have l : Fixed F (limit (F := F)) := b.inc x.fst.snd.fst
  have u := (Fixed.num 2).times b
  have c := (Fixed.num 2).times l
  have le (i : I) : (limit (a i):ℝ) ≤ T i :=
    (box_le (by unfold rows; omega) (by omega) le_rfl
      (by show limit (a i) ≤ _; omega) (room i)).2.1
  have le' (i : I) : ((2*limit (a i) : ℕ):ℝ) ≤ T i :=
    (box_le (by unfold rows; omega) (by omega) le_rfl
      (by show 2*limit (a i) ≤ _; omega) (room i)).2.1
  have m := u.payRect c fixed_evenValue a h (fun i => by
    apply box_le _ _ _ _ (room i)
    · unfold rows; omega
    · omega
    · change 2 * black (a i) ≤ rows _
      unfold rows; omega
    · omega)
  have pr := l.payTab (.int 0) fixed_price a h le
  have st := l.payTab (.bit false) ((Fixed.var (X := Input F × ℕ)).snd.lt
    (Fixed.var.fst.fst.fst)) a h le
  have g := c.payTab (.lit 0) fixed_testValue a h le'
  exact (((u.pair l).paid a h).pair (m.pair pr)).pair (st.pair g)

end Code
end NR15.Tier.Builder
