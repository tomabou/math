import NR15.Chain.Divide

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


inductive Process (goal : Actual.Middle.Target F X n) (book : Mem Page) :
    ℕ → ℕ → ℕ → Old F n → Old F n → Set (Fin n) → Set (Fin n) → ℕ →
    New F n → New F n → Mem ℕ → List (Stroke F n) → Matrix (Fin n) (Fin n) F → ℕ → Prop
  | single {i R j : ℕ} {a₁ a₀ : Old F n} {b₀ b₁ : New F n} {r : Actual.Middle.Layer F n}
      {m₀ : Mem ℕ} {G : Matrix (Fin n) (Fin n) F} {L : List (Stroke F n)}
      (e : Release r a₁ a₀ (book i) R) (q : Good goal a₀ b₀) (l : r.side = goal.color)
      (v : (Bank.area r).Nonempty) (w : Receipt goal r a₁ a₀ b₀ b₁ (book i) G m₀ L j) :
      Process goal book i 1 R a₁ a₀ (Bank.area r) (Bank.area r) (book i).2.1 b₀ b₁ m₀ L G j
  | pair {i k R d l t₂ t₁ k₁ k₂ : ℕ} {a₂ a₁ a₀ : Old F n} {S E E₂ S₁ : Set (Fin n)}
      {b₀ b₁ b₂ : New F n} {m₁ m₂ : Mem ℕ} {L₁ L₂ : List (Stroke F n)}
      {G₁ G₂ : Matrix (Fin n) (Fin n) F}
      (x : k/2 = d) (y : k=d+l) (e : S₁ ⊆ E₂)
      (w₁ : Process goal book (i+d) l (R+d) a₁ a₀ S₁ E t₁ b₀ b₁ m₁ L₁ G₁ k₁)
      (w₂ : Process goal book i d R a₂ a₁ S E₂ t₂ b₁ b₂ m₂ L₂ G₂ k₂) :
      Process goal book i k R a₂ a₀ S E (t₁+t₂) b₀ b₂ (Journal.meet n m₁ m₂)
        (L₁++L₂) (G₂*G₁) (k₁+k₂)

namespace Process
variable (proc : Process goal book i k R a₁ a₀ S E t b₀ b₁ m₀ L G j)
include proc

theorem path : Path goal.color book i k R a₁ a₀ S E t := by
  induction proc with
  | single e _ l v _ => exact .single ⟨⟨_,e,l,rfl⟩,rfl,v⟩
  | pair _ y e _ _ u v => rw [y]; exact v.join u e

theorem start : Good goal a₀ b₀ := by
  induction proc with
  | single _ q => exact q
  | pair _ _ _ _ _ u _ => exact u

theorem finish : Good goal a₁ b₁ := by
  induction proc with
  | single e q l _ proc => exact proc.valid e q l
  | pair _ _ _ _ _ _ v => exact v

theorem effect : Effect goal.rows goal.color a₀ a₁ b₀ b₁ S m₀ L G t := by
  induction proc with
  | single e q _ _ proc => exact proc.effect e q
  | pair _ _ e _ proc₂ u v => exact u.merge v (e.trans proc₂.path.support)
end Process

end NR15.Chain
