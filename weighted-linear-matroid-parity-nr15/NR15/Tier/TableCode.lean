import NR15.Tier.Trial
import NR53.Budget
import NR53.Product

/-! Executable ordinary-odd instance builder.  The original black rows
are the low b rows.  Every candidate has a separate copy of each of its
two axes.  Each candidate axis has a black slot or a white sentinel. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53

/-- Dimensions and trial color, black slots and contacts,
black and white trial values, candidate scores. -/
abbrev Input (F : Type) :=
  (ℕ × ℕ × Bool) × (Mem ℕ × Grid F) × Mem F × Mem F × Mem ℤ

abbrev Output (F : Type) :=
  (ℕ × ℕ) × (Grid F × Mem ℤ) × Mem Bool × Bool × ℕ

variable {F : Type} [Field F]
def black (x : Input F) := x.1.1
def count (x : Input F) := x.1.2.1
def white (x : Input F) := x.1.2.2
def slot (x : Input F) := x.2.1.1
def contact (x : Input F) := x.2.1.2
def blackTest (x : Input F) := x.2.2.1
def whiteTest (x : Input F) := x.2.2.2.1
def scores (x : Input F) := x.2.2.2.2

def rows (x : Input F) := 2 * black x + 1
def limit (x : Input F) := black x + count x
def pairs (x : Input F) := limit x + if white x then 1 else 0
def cols (x : Input F) := 2 * pairs x

def unit (i j : ℕ) : F := if i = j then 1 else 0

def value (x : Input F) (i j : ℕ) : F :=
  let b := black x
  let u := 2 * b
  let k := j - u
  if j < u then
    if j % 2 = 0 then unit i (j/2) else unit i (b+j/2)
  else if j < 2 * limit x then
    if slot x k < b then unit i (b + slot x k)
    else if i < b then contact x i k
    else if i = u then (if white x then 0 else whiteTest x k)
    else 0
  else if j % 2 = 0 then unit i u
  else if i < b then 0 - blackTest x i else 0

def price (x : Input F) (j : ℕ) : ℤ :=
  if j < black x then 0 else
    if j < limit x then 0 - scores x (j - black x) else 0

def seed (x : Input F) (j : ℕ) :=
  if j < black x then true else if j = limit x then white x else false

def trial (x : Input F) := if white x then 2 * limit x + 1 else 2 * black x

def build (x : Input F) : Output F :=
  ((rows x, pairs x), (rectangle (rows x) (cols x) (value x), tab 0 (pairs x) (price x)),
    tab false (pairs x) (seed x), white x, trial x)

section Code
variable [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem fixed_unit {X : Type} {u v : X → ℕ} (a : Fixed F u) (b : Fixed F v) :
    Fixed F (fun x => (unit (u x) (v x) : F)) :=
  Fixed.by_test (a.eq b) (.lit 1) (.lit 0)

theorem fixed_value : Fixed F (fun x : (Input F × ℕ) × ℕ => value x.1.1 x.1.2 x.2) := by
  have v := Fixed.var (F := F) (X := (Input F × ℕ) × ℕ)
  have x := v.fst.fst
  have b := x.fst.fst
  have i := v.fst.snd
  have j := v.snd
  have u := (Fixed.num 2).times b
  have k := j.dec u
  have d := (x.snd.fst.fst.get k)
  have test := (j.rem (.num 2)).eq (.num 0)
  have r := j.quot (.num 2)
  have l := (Fixed.num 2).times (b.inc x.fst.snd.fst)
  have init := Fixed.by_test test (fixed_unit i r) (fixed_unit i (b.inc r))
  have probe := x.fst.snd.snd.branch (.lit 0) (x.snd.snd.snd.fst.get k)
  have real := Fixed.by_test (d.lt b) (fixed_unit i (b.inc d))
    (Fixed.by_test (i.lt b) ((x.snd.fst.snd.get i).get k)
      (Fixed.by_test (i.eq u) probe (.lit 0)))
  have last := Fixed.by_test test (fixed_unit i u)
    (Fixed.by_test (i.lt b) ((Fixed.lit 0).sub (x.snd.snd.fst.get i)) (.lit 0))
  exact Fixed.by_test (j.lt u) init (Fixed.by_test (j.lt l) real last)

theorem fixed_price : Fixed F (fun x : Input F × ℕ => price x.1 x.2) := by
  have v := Fixed.var (F := F) (X := Input F × ℕ)
  have b := v.fst.fst.fst
  have k := v.snd.dec b
  have l := b.inc v.fst.fst.snd.fst
  exact Fixed.by_test (v.snd.lt b) (.int 0) (Fixed.by_test (v.snd.lt l)
    ((Fixed.int 0).minus (v.fst.snd.snd.snd.snd.get k)) (.int 0))

theorem fixed_seed : Fixed F (fun x : Input F × ℕ => seed x.1 x.2) := by
  have v := Fixed.var (F := F) (X := Input F × ℕ)
  have b := v.fst.fst.fst
  have l := b.inc v.fst.fst.snd.fst
  exact Fixed.by_test (v.snd.lt b) (.bit true)
    (Fixed.by_test (v.snd.eq l) v.fst.fst.snd.snd (.bit false))

theorem paid (a : I → Input F) (h : Budget T)
    (room : ∀ i, ((rows (a i) : ℕ):ℝ) * (2 * (limit (a i) + 1 : ℕ) : ℕ) ≤ T i) :
    Paid F a (fun i => build (a i)) T := by
  have x := Fixed.var (F := F) (X := Input F)
  have b := x.fst.fst
  have l := b.inc x.fst.snd.fst
  have w := x.fst.snd.snd
  have r : Fixed F (rows (F := F)) := ((Fixed.num 2).times b).inc (.num 1)
  have p : Fixed F (pairs (F := F)) := l.inc (w.branch (.num 1) (.num 0))
  have c : Fixed F (cols (F := F)) := (Fixed.num 2).times p
  have le (i : I) : (pairs (a i):ℝ) ≤ T i := by
    have e : pairs (a i) ≤ 2 * (limit (a i) + 1) := by unfold pairs; split <;> omega
    exact (box_le (by unfold rows; omega) (by omega) le_rfl e (room i)).2.1
  have m := r.payRect c fixed_value a h (fun i => by
    apply box_le _ _ le_rfl _ (room i)
    · unfold rows; omega
    · omega
    · unfold cols pairs; split <;> omega)
  have pr := p.payTab (.int 0) fixed_price a h le
  have st := p.payTab (.bit false) fixed_seed a h le
  have t := w.branch (((Fixed.num 2).times l).inc (.num 1)) ((Fixed.num 2).times b)
  exact ((r.pair p).paid a h).pair ((m.pair pr).pair (st.pair ((w.pair t).paid a h)))

end Code
end NR15.Tier.Builder
