import GMP.Near.Cascade.Binary

/-!
# Three-way merge with predecessor counts

Each emitted record contains a key followed by the three consumed
prefix lengths. At an equal key the leftmost input is preferred.
-/

namespace GMP.Near.Cascade.Merge

open GMP.Near.Fixed

abbrev Triple (A : Type) := A × A × A
abbrev Sizes := Triple ℕ
abbrev Streams := Triple (ℕ → ℕ)
abbrev Node := ℕ × Sizes
abbrev Page := Array Node

def zero : Node := (0,0,0,0)

def total (n : Sizes) := n.1+n.2.1+n.2.2

def monotone (f : Streams) (n : Sizes) :=
  MonotoneKeys f.1 n.1 ∧ MonotoneKeys f.2.1 n.2.1 ∧ MonotoneKeys f.2.2 n.2.2

def Fits (n v : Sizes) := v.1 ≤ n.1 ∧ v.2.1 ≤ n.2.1 ∧ v.2.2 ≤ n.2.2

def Above (f : ℕ → ℕ) (n p k : ℕ) := ∀ j < n, p ≤ j → k ≤ f j
def Below (f : ℕ → ℕ) (p k : ℕ) := ∀ j < p, f j ≤ k

def Upper (f : Streams) (n v : Sizes) (k : ℕ) :=
  Above f.1 n.1 v.1 k ∧ Above f.2.1 n.2.1 v.2.1 k ∧ Above f.2.2 n.2.2 v.2.2 k

def Lower (f : Streams) (v : Sizes) (k : ℕ) :=
  Below f.1 v.1 k ∧ Below f.2.1 v.2.1 k ∧ Below f.2.2 v.2.2 k

structure Valid (f : Streams) (n : Sizes) (z : Node) : Prop where
  fits : Fits n z.2
  lower : Lower f z.2 z.1
  upper : Upper f n z.2 z.1

structure Transition (f : Streams) (n : Sizes) (z w : Node) : Prop where
  valid : Valid f n w
  step : total w.2 = total z.2+1
  next : z.1 ≤ w.1
  bound : Upper f n z.2 w.1

def heads (f : Streams) (v : Sizes) : Sizes :=
  (f.1 v.1,f.2.1 v.2.1,f.2.2 v.2.2)

def winner (n v h : Sizes) :=
  if decide (v.1 < n.1) && (decide (n.2.1 ≤ v.2.1) || decide (h.1 ≤ h.2.1)) &&
      (decide (n.2.2 ≤ v.2.2) || decide (h.1 ≤ h.2.2)) then 0 else
  if decide (v.2.1 < n.2.1) && (decide (n.2.2 ≤ v.2.2) || decide (h.2.1 ≤ h.2.2))
    then 1 else 2

def step (n v h : Sizes) : Node :=
  let w := winner n v h
  if w = 0 then (h.1,v.1+1,v.2.1,v.2.2) else
  if w = 1 then (h.2.1,v.1,v.2.1+1,v.2.2) else
  (h.2.2,v.1,v.2.1,v.2.2+1)

def next (f : Streams) (n : Sizes) (z : Node) := step n z.2 (heads f z.2)

def stepAt (y : Sizes × Sizes × Sizes) := step y.1 y.2.1 y.2.2

def stepFormula {F : Type} [Field F] [DecidableEq F] : Formula F stepAt := by fixed_formula

variable {f : ℕ → ℕ} {n p a b : ℕ} {s : Streams} {t v : Sizes}

theorem Below.extend (h : Below f p a) (le : a ≤ b) : Below f p b :=
  fun _ lt => (h _ lt).trans le

theorem Below.take (h : Below f p a) (le : a ≤ f p) : Below f (p+1) (f p) := by
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
  · exact le_rfl
  exact (h j lt).trans le

theorem Above.head (h : MonotoneKeys f n) (le : p < n → a ≤ f p) :
    Above f n p a := fun _ lt hp => (le (hp.trans_lt lt)).trans (h hp lt)

theorem Above.grow (h : Above f n p a) : Above f n (p+1) a :=
  fun _ lt le => h _ lt (Nat.le_of_succ_le le)

theorem Fits.eq (a : Fits t v) (bound : total t ≤ total v) : v = t := by
  unfold Fits at a
  unfold total at bound
  simp only [Prod.ext_iff]
  omega

theorem Valid.zero (s : Streams) (t : Sizes) : Valid s t Merge.zero := by
  unfold Merge.zero
  constructor <;> simp [Fits,Upper,Lower,Below,Above]

end GMP.Near.Cascade.Merge
