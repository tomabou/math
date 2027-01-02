import NR15.Avenue.Charge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}

variable {S U V : Set ℕ} {z z' : ℕ → Option ℤ} {Z : Finset ℕ} {off : ℕ → ℤ}


def future (c : Deck F n) (L : List (Stroke F n)) (i : Fin n) :=
  high c i - low c i L

theorem eq_future (q : Trail a c L) : future c L = width c a (reverse L) := by
  ext i
  rw [future,width,q.low_reverse]

def owed (κ : Archive F (Fin n)) (c : Deck F n) (σ : Fin n → ℤ) (L : List (Stroke F n)) :=
  {k | ∃ i f d, Route κ c σ i 0 κ.count f ∧ d < future c L i ∧ f d = k}

def reserve (κ : Archive F (Fin n)) (c : Deck F n) (σ : Fin n → ℤ)
    (X : List (Fin n)) (L : List (Stroke F n)) :=
  cash κ X (owed κ c σ L)

theorem after (q : Trail a b L₁) (z₀ : Trail b c L₂) :
    owed κ c σ L₂ ⊆ owed κ c σ (L₁++L₂) := by
  rintro k ⟨i,f,d,g,v,h⟩
  refine ⟨i,f,d,g,?_,h⟩
  rw [future,q.low_append z₀]
  unfold future at v
  omega

theorem passed (q : Trail a c L) (y₀ : Firm c χ)
    (v₀ : Route κ c σ i 0 κ.count f) (h : d < high c i) (m₀ : future c L i ≤ d) :
    f d ∉ owed κ c σ L := by
  rintro ⟨j,v,l,g,u,y⟩
  rw [eq_future q] at m₀ u
  have t := u.trans_le (q.rev.short _)
  have k := Avenue.aligned y₀ g v₀ t h y
  subst l
  have o : i ∈ zone c d j := (support g y₀.toAligned t _).mp (by
    rw [y];exact (support v₀ y₀.toAligned h _).mpr ⟨h.le,rfl⟩)
  exact m₀.not_gt (q.rev.closed.full j _ u _ o)

theorem debt (q : Trail a b L₁) (z₀ : Trail b c L₂) (e : d < future b L₁ i)
    (y₀ : width b c L₂ i ≤ d) :
    dest b c L₂ i d < future c (L₁++L₂) i ∧
      future c L₂ i ≤ dest b c L₂ i d := by
  unfold future at *
  rw [q.low_append z₀]
  have w := target z₀ y₀
  have := z₀.last i
  have := z₀.shift i
  omega


end NR15.Avenue
