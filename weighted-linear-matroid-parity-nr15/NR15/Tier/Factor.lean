import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Outer-product certificates for the active-row argument. The two
coordinates are functions of the row and column labels respectively.
An owner specifies the first nonzero argument on one of these sides.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Factorization
open Finset

variable {F L : Type} [Field F] [DecidableEq L]

structure Atom (L F : Type) where
  r : L → F
  c : L → F

def Atom.atPair (p : Atom L F) (x y : L) := p.r x * p.c y

def Lead (key : L → ℤ) (g : L → F) (x : L) : Prop :=
  g x ≠ 0 ∧ ∀ t, g t ≠ 0 → key x ≤ key t

def Atom.Own (key : L → ℤ) (side : L → Bool) (p : Atom L F) (x : L) : Prop :=
  if side x then Lead key p.c x else Lead key p.r x

def Owns (key : L → ℤ) (side : L → Bool) (s : Finset L) (f : L → Atom L F) :=
  ∀ z ∈ s, (f z).Own key side z

def Value (s : Finset L) (f : L → Atom L F) (x y : L) :=
  ∑ z ∈ s, (f z).atPair x y

def First (key : L → ℤ) (s : Finset L) (f : L → Atom L F) (x y : L) :=
  ∀ i j, key i + key j < key x + key y → ∀ z ∈ s, (f z).atPair i j = 0

variable {s : Finset L} {key : L → ℤ} {side : L → Bool} {f : L → Atom L F}
  {x y z : L}

omit [DecidableEq L] in
theorem First.leading (a : First key s f x y) (hz : z ∈ s)
    (nz : (f z).atPair x y ≠ 0) : Lead key (f z).r x ∧ Lead key (f z).c y := by
  have r := left_ne_zero_of_mul nz
  have c := right_ne_zero_of_mul nz
  constructor
  · refine ⟨r, fun i n => le_of_not_gt (fun g => ?_)⟩
    exact mul_ne_zero n c (a i y (add_lt_add_left g _) z hz)
  · refine ⟨c, fun j n => le_of_not_gt (fun g => ?_)⟩
    exact mul_ne_zero r n (a x j (add_lt_add_right g _) z hz)

omit [DecidableEq L] in
theorem Lead.unique {g : L → F} (h : Lead key g x) (i : Function.Injective key)
    (k : Lead key g y) : x = y :=
  i (le_antisymm (h.2 _ k.1) (k.2 _ h.1))

omit [DecidableEq L] in
theorem First.hit (a : First key s f x y) (own : Owns key side s f)
    (inj : Function.Injective key) (hz : z ∈ s) (nz : (f z).atPair x y ≠ 0) :
    z = x ∧ side z = false ∨ z = y ∧ side z = true := by
  obtain ⟨r,c⟩ := a.leading hz nz
  have h := own z hz
  cases e : side z
  · rw [Atom.Own, e, ite_eq_right (by decide)] at h
    exact Or.inl ⟨h.unique inj r,rfl⟩
  · rw [Atom.Own, e, ite_eq_left rfl] at h
    exact Or.inr ⟨h.unique inj c,rfl⟩

def adjust (f : L → Atom L F) (x y : L) (a : F) (z : L) : Atom L F :=
  if z = x then ⟨(f x).r,fun t => (f x).c t + a * (f y).c t⟩
  else if z = y then ⟨fun t => (f y).r t - a * (f x).r t,(f y).c⟩
  else f z

theorem Owns.adjust (h : Owns key side s f) (rx : side x = false) (cy : side y = true)
    (a : F) : Owns key side s (Factorization.adjust f x y a) := by
  intro z hz
  have u := h z hz
  by_cases i : z = x
  · subst z
    simpa [Atom.Own,Factorization.adjust,rx] using u
  by_cases j : z = y
  · subst z
    simpa [Atom.Own,Factorization.adjust,cy,i] using u
  simpa [Factorization.adjust,i,j] using u

theorem at_adjust (ne : y ≠ x) (a : F) (i j : L) :
    (adjust f x y a x).atPair i j + (adjust f x y a y).atPair i j =
      (f x).atPair i j + (f y).atPair i j := by
  simp [Atom.atPair,adjust,ne]
  ring

theorem sum_two {M : Type} [AddCommMonoid M] (hx : x ∈ s) (hy : y ∈ s) (ne : y ≠ x)
    (g : L → M) :
    ∑ i ∈ s, g i = g x + g y + ∑ i ∈ (s.erase x).erase y, g i := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨ne,hy⟩),add_sum_erase _ _ hx]

theorem value_adjust (hx : x ∈ s) (hy : y ∈ s) (ne : y ≠ x) (a : F) :
    Value s (adjust f x y a) = Value s f := by
  funext i j
  rw [Value,Value,sum_two hx hy ne,sum_two hx hy ne,at_adjust ne]
  congr 1
  apply sum_congr rfl
  intro z hz
  obtain ⟨ny,g⟩ := mem_erase.mp hz
  simp only [adjust,ite_eq_right (mem_erase.mp g).1,ite_eq_right ny]

omit [DecidableEq L] in
theorem Lead.zero {g : L → F} (a : Lead key g x) (h : key z < key x) : g z = 0 := by
  by_contra n
  exact h.not_ge (a.2 z n)

theorem adjust_earlier (rx : Lead key (f x).r x) (cy : Lead key (f y).c y)
    (a : F) (i j : L) (lt : key i + key j < key x + key y) (z : L) :
    (adjust f x y a z).atPair i j = (f z).atPair i j := by
  have e : (f x).r i = 0 ∨ (f y).c j = 0 := by
    by_cases n : key i < key x
    · exact Or.inl (rx.zero n)
    · exact Or.inr (cy.zero (by omega))
  unfold adjust
  split_ifs <;> subst_vars <;> rcases e with h|h <;> simp [Atom.atPair,h]

end NR15.Tier.Factorization
