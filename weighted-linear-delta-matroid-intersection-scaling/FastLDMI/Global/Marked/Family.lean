import FastLDMI.Global.Marked.High

/-! # Parameterizing the two remaining marked services by their executable kernels -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

abbrev Positive : Type 1 :=
  MM.Kernels → (K : Type) → [Field K] → [DecidableEq K] →
  (m i N u : ℕ) → (data : Label m i) → Geometry m i N u data →
    Handler (Term m i) (Fin i) K

abbrev Finder : Type 1 :=
  MM.Kernels → (K : Type) → [Field K] → [DecidableEq K] →
  (m i N u : ℕ) → (data : Label m i) → Geometry m i N u data →
    Side (Term m i) (Fin i) K

def Positive.Valid (w : Positive) : Prop :=
  ∀ {ε : ℝ} (q : Arithmetic ε), ∃ f g : ℕ → ℕ, Series f ε ∧ Series g ε ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data), ∃ e, e ≤ f N*N*data.M ∧
      Handles (w q.kernels K m i N u data h) N data.M (largeLimit N) (g N) e

def Finder.Valid (w : Finder) (p : Positive) : Prop :=
  ∀ {ε : ℝ} (q : Arithmetic ε), ∃ f g : ℕ → ℕ, Series f ε ∧ Series g ε ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data), ∃ e, e ≤ f N*N*data.M ∧
      Side.Valid (w q.kernels K m i N u data h) (p q.kernels K m i N u data h)
        data N (largeLimit N) (g N) e

open Tier.Emit

def control (g : MM.Kernels) {m i : ℕ}
    (w : Handler (Term m i) (Fin i) K) (s : Side (Term m i) (Fin i) K) :
    Controller (Term m i) (Fin i) K :=
  ⟨ordinal _,ordinal i,both m i,g,w,s⟩

def upper (w : Positive) (s : Finder) : UpperFamily :=
  fun g K _ _ m i N u data h =>
    high (control g (w g K m i N u data h) (s g K m i N u data h)) data

end
end FastLDMI.Global.Marked
