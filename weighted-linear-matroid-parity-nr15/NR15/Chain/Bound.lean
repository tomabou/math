import NR15.Chain.Arithmetic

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


def Budget (δ : ℝ) (p : Mouth.Scale) (H N h J : ℕ) (κ : Spin.Archive F (Fin n))
    (X₀ : List (Fin n)) (b₀ b₁ : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L L₃ : List (Stroke F n)) (S E : Set (Fin n)) (t j u : ℕ) :=
  (j:ℝ) + u * bid δ N H (count p h κ X₀ b₀.state b₁.state c σ L L₃ J N t S E)

set_option maxHeartbeats 1800000 in
theorem Process.bound (q : Process goal book i k R a₁ a₀ S E t b₀ b₁ m₀ L G j)
    (d₀ : 0 ≤ δ) (s₀ : Stage p goal.color goal.rows H N h J)
    (e : Volume.End κ (deck n b₁.state) c L₃ goal.color (leafPrice n b₁.state) σ)
    (x₀ : t ≤ H) (y₀ : Mouth.mass p S ≤ 2*p.2.2) (X₀ : List (Fin n))
    (v₀ : k ≤ 2^u) :
    ∃ v, Works δ p H book i k R goal.rows S a₀ b₀ b₁ m₀ t v ∧
      v ≤ Budget δ p H N h J κ X₀ b₀ b₁ c σ L L₃ S E t j u := by
  induction q generalizing L₃ u with
  | single r q _ _ w =>
    refine ⟨_,fun _ _ _ s t => ready_slot r w q s t,?_⟩
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (by unfold bid; exact mul_nonneg (zero_le_one.trans (Volume.rate_pos d₀ s₀.height _)) (Nat.cast_nonneg _)))
  | @pair i k R d l t₂ t₁ k₁ k₂ a₂ a₁ a₀ S E E₂ S₁ b₀ b₁ b₂ m₁ m₂ L₁ L₂ G₁ G₂ x y z q₁ q₂ u₁ u₂ =>
    have r := q₁.path.pos
    have s := q₂.path.pos
    obtain _|u := u
    · simp at v₀; omega
    obtain ⟨w₁,w₂⟩ := half_size v₀ x y
    have ss := z.trans q₂.path.support
    have h₁ := (Mouth.monotone ss).trans y₀
    have a₁ := q₁.path.time
    have a₂ := q₂.path.time
    obtain ⟨_,e₁,b₁⟩ := u₁ (q₂.prior e) (by omega) h₁ w₁
    obtain ⟨_,e₂,b₂⟩ := u₂ e (by omega) y₀ w₂
    have w := cover d₀ q₁.effect.story q₁.effect.recent h₁ (q₂.prior e) X₀ s₀.toShape
      (by omega) (le_refl _)
    refine ⟨_,Works.parent q₁.start x y s r s₀ (by omega) q₂.path.marked q₁.path.marked ss
      q₁.effect w e₁ e₂,?_⟩
    have vol := Volume.cost_add (κ:=κ) (X:=X₀) (σ:=σ) p h J
      q₁.effect.story.axis.trail q₂.effect.story.axis.trail e.course.trail
    exact bid_pair d₀ s₀.height (pairs p q₁.path.support z q₂.path.support vol)
      (bid_mono d₀ s₀.height (top p q₁.path.support ss vol (Nat.le_trans r a₁) a₂)) b₁ b₂

end NR15.Chain
