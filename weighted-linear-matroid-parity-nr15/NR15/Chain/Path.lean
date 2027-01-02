import NR15.Chain.Works

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}


structure Layer (χ : Fin n → Bool) (b : Page) (o : ℕ)
    (a₁ a₀ : Old F n) (S : Set (Fin n)) (t : ℕ) : Prop where
  actual : ∃ r, Release r a₁ a₀ b o ∧ r.side = χ ∧ S = Bank.area r
  time : t = b.2.1
  live : S.Nonempty

theorem Layer.marked (e : Layer χ (book i) R a₁ a₀ S t) : Marked S (book i).1 := by
  obtain ⟨r,w,_,rfl⟩ := e.actual
  exact w.masked

theorem Layer.pos (e : Layer χ (book i) R a₁ a₀ S t) : 1 ≤ t := by
  obtain ⟨r,w,_,k⟩ := e.actual
  obtain ⟨x,m⟩ := e.live
  rw [e.time]
  rw [k] at m
  exact Nat.le_trans (show 1 ≤ r.hours x from m) (w.hour x)

inductive Path (χ : Fin n → Bool) (book : Mem Page) :
    ℕ → ℕ → ℕ → Old F n → Old F n → Set (Fin n) → Set (Fin n) → ℕ → Prop
  | single {i R : ℕ} {a₁ a₀ : Old F n} {S : Set (Fin n)} {t : ℕ} (e : Layer χ (book i) R a₁ a₀ S t) :
      Path χ book i 1 R a₁ a₀ S S t
  | cons {i k R t₂ t₁ : ℕ} {a₂ a₁ a₀ : Old F n} {S E U : Set (Fin n)}
      (e : Layer χ (book i) R a₂ a₁ S t₂)
      (q : Path χ book (i+1) k (R+1) a₁ a₀ U E t₁) (z : U ⊆ S) :
      Path χ book i (k+1) R a₂ a₀ S E (t₁+t₂)

namespace Path
variable (u₀ : Path χ book i k R a₁ a₀ S E t)
include u₀

theorem pos : 0 < k := by cases u₀ <;> omega

theorem time : k ≤ t := by
  induction u₀ with
  | single e => exact e.pos
  | cons e _ _ y => exact Nat.add_le_add y e.pos

theorem support : E ⊆ S := by
  induction u₀ with
  | single => exact Set.Subset.rfl
  | cons _ _ e h => exact h.trans e

theorem marked : Marked S (book i).1 := by
  cases u₀ with
  | single e | cons e => exact e.marked

end Path


end NR15.Chain
