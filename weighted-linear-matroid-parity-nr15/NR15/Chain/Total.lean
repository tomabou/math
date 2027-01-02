import NR15.Chain.Price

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

variable {Z : Grid F × Grid F}

def time (δ : ℝ) (p : Mouth.Scale) (H N h J : ℕ) (κ : Spin.Archive F (Fin n))
    (X₀ : List (Fin n)) (b₀ b₁ : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L L₃ : List (Stroke F n)) (S : Set (Fin n)) (t j : ℕ) :=
  amount δ N H j (sum N t p S
    (Volume.cost p h κ X₀ (deck n b₀.state) (deck n b₁.state) c σ L L₃ J))

set_option maxHeartbeats 1200000 in
theorem Process.total (q : Process goal book i k R a₁ a₀ S E t b₀ b₁ m₀ L G j)
    (d₀ : 0 ≤ δ) (s₀ : Stage p goal.color goal.rows H N h J)
    (e : Volume.End κ (deck n b₁.state) c L₃ goal.color (leafPrice n b₁.state) σ)
    (x₀ : t ≤ H) (y₀ : Mouth.mass p S ≤ 2*p.2.2) (X₀ : List (Fin n))
    (t₀ : R+k ≤ H) {D : Desk F} (z₀ : Filled goal.rows H a₀ b₀ D) :
    ∃ Y, Filled goal.rows H a₁ b₁ Y ∧ Whole δ (strip p H book i k R,D) Y
      (time δ p H N h J κ X₀ b₀ b₁ c σ L L₃ S t j) := by
  have k₂ : k ≤ 2^(logFactor N+1) :=
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left k R) (t₀.trans s₀.tall))
      (Nat.le_add_right N 2)).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  obtain ⟨v,w,b⟩ := q.bound d₀ s₀ e x₀ y₀ X₀ k₂
  have g₀ := cover d₀ q.effect.story q.effect.recent y₀ e X₀ s₀.toShape x₀ le_rfl
  obtain ⟨a,k₁,g⟩ := z₀.update q.start q.effect q.path.marked s₀ g₀ k R
  exact ⟨_,a,_,_,_,_,z₀.result w t₀,k₁,g,rfl,b.trans (budget d₀ s₀.height),
    estimate d₀ s₀.height _ (sum_le s₀.wide _),
    estimate d₀ s₀.height _ (sum_le s₀.tall _)⟩

end NR15.Chain
