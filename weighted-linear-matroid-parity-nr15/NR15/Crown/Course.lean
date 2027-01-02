import NR15.Crown.Keep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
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
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

inductive Course (χ : Fin n → Bool) :
    Deck F n → Deck F n → List (Stroke F n) → (Fin n → ℤ) → (Fin n → ℤ) → Prop where
  | nil {a : Deck F n} {π : Fin n → ℤ} (w : Aligned a) : Course χ a a [] π π
  | cons {b : Deck F n} {r : Stroke F n} {L : List (Stroke F n)} {π ρ σ : Fin n → ℤ}
      (h : Join r π ρ χ) (v : Course χ r.right b L ρ σ) :
      Course χ r.left b (r::L) π σ

namespace Course
variable (c₀ : Course χ a b L₁ π ρ)
include c₀

theorem chain (g : Course χ b c L₂ ρ σ) : Course χ a c (L₁++L₂) π σ := by
  induction c₀ with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem trail : Trail a b L₁ := by
  induction c₀ with
  | nil w => exact .nil w
  | cons h _ ih => exact .cons h.both ih

theorem stable : ∀ r ∈ L₁, Stable r := by
  induction c₀ with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.mpr ⟨h.cells,ih⟩

theorem save (h : 0 < low b i L₁) : ρ i = π i := by
  induction c₀ with
  | nil => rfl
  | cons w _ ih =>
    rw [low,lt_min_iff] at h
    exact (ih h.2).trans (w.fixed _ h.1)

theorem retain (g : width a b L₁ i ≤ d) (v : d < high a i)
    (u : high a i + t = high b i + d) :
    point a i d = point b i t ∧ depot a d i = depot b t i ∧ base a π d i = base b ρ t i := by
  obtain ⟨_,e,h⟩ := c₀.trail.survivor c₀.stable g v u
  have y := c₀.save (i:=i) (by have w := c₀.trail.shift i; omega)
  exact ⟨e,by simp only [depot,cached,h],by simp only [base,cached,h,y]⟩

theorem extend (h : Trail a c L₂) (s : Bright a π χ (width a c L₂)) :
    Bright b ρ χ (width b c (reverse L₁ ++ L₂)) := by
  induction c₀ generalizing L₂ with
  | nil => exact s
  | @cons b r L _ _ _ v _ ih =>
    rw [Ridge.reverse,List.reverse_cons,List.map_append,List.append_assoc]
    exact ih (.cons (r:=r.rev) v.both.reverse h) (v.step h s)

theorem bright : Bright b ρ χ (width b a (reverse L₁)) := by
  have v : Bright a π χ (width a a []) := by
    intro i d g
    simp [Ridge.width,low] at g
  simpa only [List.append_nil] using c₀.extend (.nil c₀.trail.left) v

end Course


end NR15.Crown
