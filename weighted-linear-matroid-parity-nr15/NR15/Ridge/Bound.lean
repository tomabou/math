import NR15.Ridge.Span

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}

def width (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n) :=
  high a i - low b i L

structure Closed (a : Deck F n) (m : Fin n → ℕ) : Prop where
  short : ∀ i, m i ≤ high a i
  full : ∀ i d, d < m i → ∀ j ∈ zone a d i, d < m j

namespace Trail
variable (h₀ : Trail a b L₁)
include h₀

theorem short (i : Fin n) : width a b L₁ i ≤ high a i := Nat.sub_le ..

theorem shift (i : Fin n) : high a i = low b i L₁ + width a b L₁ i :=
  (Nat.add_sub_of_le (h₀.start i)).symm

theorem bound (i : Fin n) : width a b L₁ i ≤ L₁.length := by
  induction h₀ with
  | nil => simp [width,low]
  | @cons _ r _ e _ ih =>
    have u := e.height i
    have t := e.down.one i
    unfold width at *
    rw [low,List.length_cons]
    omega

omit h₀ in
theorem step (g : r₀.Valid) (i : Fin n) (h : Trail r₀.right b L₁) :
    width r₀.left b (r₀::L₁) i = (width r₀.right b L₁ i + r₀.fall i) - r₀.rise i := by
  have u := g.height i
  unfold width
  rw [low]
  by_cases e : r₀.fall i = 0
  · omega
  have c := (g.exclusive i).resolve_right e
  have t := g.down.one i
  have l : low b i L₁ ≤ high r₀.right i := by
    exact h.start i
  omega

theorem closed : Closed a (width a b L₁) := by
  refine ⟨h₀.short,?_⟩
  induction h₀ with
  | nil => simp [width,low]
  | @cons b r L w h ih =>
    intro i d l j y
    have u := l.trans_le ((Trail.cons w h).short i)
    obtain ⟨v,o⟩ := w.same u.le y
    rw [step w i h] at l
    rw [step w j h,v,o]
    by_cases a : d + r.rise i < r.fall i
    · omega
    have l' : d + r.rise i - r.fall i < width r.right b L i := by omega
    have m := (w.zone_eq (t:=d+r.rise i-r.fall i) u.le (by omega)).2.1
    rw [m] at y
    have z := ih i _ l' j y
    omega
end Trail


end NR15.Ridge
