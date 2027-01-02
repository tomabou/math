import NR15.Shear.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

/-- A certificate. Its prices do not have to be exposed to the algorithm. -/
structure Loose (x : Chart F) (q : Grid ℤ) : Prop where
  fixed : ∀ t < len x, ∀ i < size x, tip x t ≠ i → q (t+1) i = q t i
  cover : ∀ t < len x, ∀ i < size x, coef x i t ≠ 0 → hit (bands x t) (q t i)

abbrev Pick := Bool × Bool × ℤ

def save (x : Chart F) (i t : ℕ) (a : Pick) : Pick :=
  if a.1 then a
  else if tip x t = i then (true,a.2)
  else if coef x i t = 0 then a
  else (false,true,if a.2.1 ∧ (bands x t).1 ≤ a.2.2 then a.2.2 else (bands x t).1)

def seen (x : Chart F) (i : ℕ) := scan (false,false,0) (save x i)
def initial (x : Chart F) (i : ℕ) := (seen x i (len x)).2.2
def keyed (x : Chart F) : Chart F :=
  (x.1,x.2.1,(tab 0 (size x) (initial x),bands x),old x)

theorem seen_next (x : Chart F) (i t : ℕ) :
    seen x i (t+1) = save x i t (seen x i t) := rfl

theorem const_before (d : Loose x q) (h : i < size x) (b : t ≤ len x)
    (e : (seen x i t).1 = false) : q t i = q 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [seen_next,save] at e
    have a : (seen x i t).1 = false := by by_contra! w; simp_all only [Bool.not_eq_false] <;> simp_all
    have z : tip x t ≠ i := by intro z; simp [a,z] at e
    rw [d.fixed _ b i h z,ih (by omega) a]

theorem step_closed (x : Chart F) (i t : ℕ) (m : (seen x i t).1 = true ∨ tip x t = i) :
    (seen x i (t+1)).1 := by
  rw [seen_next,save]
  rcases m with h|h
  · simp [h]
  · cases b : (seen x i t).1 <;> simp [b,h]


end NR15.Shear
