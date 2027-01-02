import NR15.Ridge.Cross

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

structure Stroke (F : Type) (n : ℕ) where
  left : Deck F n
  right : Deck F n
  peak : Deck F n
  rise : Fin n → ℕ
  fall : Fin n → ℕ

def stroke (w : Look A z P) : Stroke F n :=
  ⟨deck n z,deck n (hopBack z),crest w,swell w,fall w⟩

namespace Stroke
variable {r₀ : Stroke F n}

def Valid (r : Stroke F n) := Swap r.left r.right r.peak r.rise r.fall
def rev (r : Stroke F n) : Stroke F n := ⟨r.right,r.left,r.peak,r.fall,r.rise⟩
theorem reverse (h : r₀.Valid) : r₀.rev.Valid := Swap.reverse h
end Stroke

inductive Trail : Deck F n → Deck F n → List (Stroke F n) → Prop where
  | nil {a : Deck F n} (h : Aligned a) : Trail a a []
  | cons {b : Deck F n} {r : Stroke F n} {L : List (Stroke F n)}
      (h : r.Valid) (t : Trail r.right b L) : Trail r.left b (r::L)

variable {L₁ L₂ : List (Stroke F n)}

theorem Trail.left (h : Trail a b L₁) : Aligned a := by
  cases h with
  | nil w => exact w
  | cons w _ => exact w.up.base

theorem Trail.right (h : Trail a b L₁) : Aligned b := by
  induction h with
  | nil w => exact w
  | cons _ _ ih => exact ih

theorem Trail.chain (h : Trail a b L₁) (g : Trail b c L₂) : Trail a c (L₁ ++ L₂) := by
  induction h with
  | nil => exact g
  | cons w _ ih => exact .cons w (ih g)

def reverse (L : List (Stroke F n)) := L.reverse.map Stroke.rev

theorem Trail.rev (h : Trail a b L₁) : Trail b a (reverse L₁) := by
  induction h with
  | nil w => exact .nil w
  | @cons _ r _ w _ ih =>
    rw [reverse,List.reverse_cons,List.map_append]
    exact ih.chain (.cons (r:=r.rev) w.reverse (.nil w.up.base))

def low (b : Deck F n) (i : Fin n) : List (Stroke F n) → ℕ
  | [] => high b i
  | r :: l => min (high r.left i) (low b i l)

theorem Trail.start (h : Trail a b L₁) (i : Fin n) : low b i L₁ ≤ high a i := by
  cases h with
  | nil => exact le_rfl
  | cons => exact min_le_left .. 

theorem Trail.last (h : Trail a b L₁) (i : Fin n) : low b i L₁ ≤ high b i := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact (min_le_right ..).trans ih

theorem Trail.low_append (h : Trail a b L₁) (g : Trail b c L₂) (i : Fin n) :
    low c i (L₁ ++ L₂) = min (low b i L₁) (low c i L₂) := by
  induction h with
  | nil => exact (min_eq_right (g.start i)).symm
  | cons _ _ ih => rw [List.cons_append,low,ih g,low,min_assoc]


end NR15.Ridge
