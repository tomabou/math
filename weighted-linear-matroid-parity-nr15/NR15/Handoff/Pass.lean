import NR15.Handoff.Half

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}
variable {a₀ : Grid F × Grid F} {b₁ b₂ : ℕ}


def allFee (δ : ℝ) (N H Q : ℕ) (p : Mouth.Scale) (C : Set (Fin n)) :=
  bid δ N H (Q+(n+Mouth.mass p C))

theorem Covered.turn (q : Covered δ p χ b t H N h J Q G s C)
    (m : Marked C f) (g₀ : Stays C G)
    (e : Space p χ b₁ b₂ t H N h J) (y₀ : b₂ ≤ n)
    (j₁ : b₂ * (ids f b₁).1 ≤ Mouth.mass p C) (y : Twin b₁ b₂ K a₀) :
    Twin b₂ b₁ (G * K)ᵀ (turn (change s b₁ b₂ f a₀)) ∧
      Good δ (change s b₁ b₂ f a₀) (allFee δ N H Q p C) := by
  obtain ⟨y₁,y₂⟩ := q.actions _ _ e _ _ (y.fst.lists y₀)
  have z₀ := mult y₁
  have z₁ := z₀.flip y.snd g₀ m
  refine ⟨⟨z₁,?_⟩,q.one,?_,?_,y₂.mono (bid_mono q.log q.shape.height ?_)⟩
  · rw [transpose_transpose]
    exact z₀
  · exact bid_ge q.log q.shape.height ((e.color.1.trans q.nle).trans (Nat.le_add_right ..))
  · rw [← Nat.cast_mul]
    exact bid_ge q.log q.shape.height (j₁.trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..)))
  exact Nat.add_le_add_left ((min_le_right ..).trans (Nat.add_le_add_right y₀ _)) _

abbrev Both (F : Type) := (Call F × ℕ × Mem Bool) × Grid F × Grid F

def first (y : Both F) := change y.1.1 y.1.2.1 (count y.1.1) y.1.2.2 y.2
def second (y : Both F) := change y.1.1 (count y.1.1) y.1.2.1 y.1.2.2 (turn (first y))
def modify (y : Both F) := turn (second y)
def Done (δ : ℝ) (y : Both F) (v : ℝ) := Good δ (first y) v ∧ Good δ (second y) v


end NR15.Handoff
