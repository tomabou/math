import Rank2.Arch.Rating
import Rank2.HeightLang.Fraction
import Mathlib.Data.Nat.Find

/-! Saturate the expression gauge *above* the desired bound. This
supplies a total height on K even if the given entries do not generate K.
At or below the bound the ordinary fractional certificate is mandatory. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Synth
open Classical

variable {K : Type} [Field K] {x : ℕ → K} {b c a : ℕ} {y z : K}

def scaled (x : ℕ → K) (a b : ℕ) (y : K) := a < b ∨ Integral x b y

theorem scaled.mono (hy : scaled x a b y) (h : b ≤ c) : scaled x a c y :=
  hy.imp (fun h' => lt_of_lt_of_le h' h) (fun h' => h'.mono h)

theorem scaled.neg (hy : scaled x a b y) : scaled x a b (-y) :=
  hy.imp_right Integral.neg

theorem scaled.mul (hy : scaled x a b y) (hz : scaled x a c z) : scaled x a (b+c) (y*z) := by
  rcases hy with h|h
  · exact Or.inl (by omega)
  rcases hz with e|e
  · exact Or.inl (by omega)
  exact Or.inr (h.mul e)

theorem scaled.add (hy : scaled x a b y) (hz : scaled x a b z) : scaled x a (b+1) (y+z) := by
  by_cases he : a < b
  · exact Or.inl (by omega)
  exact Or.inr ((hy.resolve_left he).add (hz.resolve_left he))

theorem scaled.sum {I : Type} {s : Finset I} {u : I → K} (hu : ∀ i, scaled x a b (u i))
    (hc : s.card ≤ 2^c) : scaled x a (b+c) (∑ i ∈ s, u i) := by
  by_cases he : a < b
  · exact Or.inl (by omega)
  exact Or.inr (Integral.sum (fun i => (hu i).resolve_left he) hc)

theorem admissible (x : ℕ → K) (a : ℕ) (y : K) : ∃ b, a < b ∨ Fraction x b y :=
  ⟨a+1, Or.inl (Nat.lt_succ_self _)⟩

def charge (x : ℕ → K) (a : ℕ) (y : K) : ℕ :=
  Nat.find (admissible x a y)

theorem charge_le (hy : Fraction x b y) (a : ℕ) : charge x a y ≤ b :=
  Nat.find_min' (admissible x a y) (Or.inr hy)

theorem charge_iff : charge x a y ≤ a ↔ Fraction x a y := by
  refine ⟨fun h => ?_,fun h => charge_le h a⟩
  have hs : a < charge x a y ∨ Fraction x (charge x a y) y :=
    Nat.find_spec (admissible x a y)
  exact (hs.resolve_left (not_lt.mpr h)).mono h

def scale [CharZero K] (x : ℕ → K) (a : ℕ) : Rating K where
  char := inferInstance
  cost := charge x a
  valid := scaled x a
  mono := scaled.mono
  zero := Or.inr (Integral.zero x)
  one := Or.inr (Integral.one x)
  neg := scaled.neg
  mul := scaled.mul
  add := scaled.add
  sum := scaled.sum
  repr := by
    intro y
    have hs : a < charge x a y ∨ Fraction x (charge x a y) y :=
      Nat.find_spec (admissible x a y)
    rcases hs with h|⟨d,hd,hy,hdy⟩
    · exact ⟨1,one_ne_zero,Or.inl h,Or.inl h⟩
    · exact ⟨d,hd,Or.inr hy,Or.inr hdy⟩
  price := by
    intro y d b hd hy hz
    apply le_trans _ (Nat.le_add_right ..)
    apply Nat.find_min' (admissible x a y)
    by_cases h : a < b
    · exact Or.inl h
    exact Or.inr ⟨d,hd,hy.resolve_left h,hz.resolve_left h⟩

end Rank2.Synth
