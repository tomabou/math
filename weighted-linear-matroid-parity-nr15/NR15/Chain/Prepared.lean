import NR15.Chain.Scale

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


def fee (δ : ℝ) (N H Q : ℕ) (p : Mouth.Scale) (S E : Set (Fin n)) (d : ℕ) :=
  bid δ N H (Q + Mouth.mass p (S \ E) + N*d)

theorem grow {u : Batch F} (w₀ : Handoff.Ready δ u c₀) (e : c₀ ≤ c₁) :
    Handoff.Ready δ u c₁ :=
  ⟨w₀.pos.trans e,w₀.wide.trans e,w₀.rows.trans e,fun r => (w₀.area r).trans e,
    fun r => (w₀.pass r).mono e⟩

structure Prepared (δ : ℝ) (x : Task F) (y : Answer F) (t : ℝ) : Prop where
  contacts : Handoff.Ready δ (changes x y) t
  asks : Journal.PaidAt δ (ask (report x y) (axes x) (split x) (segment x)) t
  num : (split x:ℝ) ≤ t
  box : (axes x:ℝ)*(split x) ≤ t

theorem prepare (q : Covered δ p χ b t H N h J Q G (report x y) E)
    (d₀ : axes x = n) (d₂ : split x = d)
    (u₀ : d ≤ H)
    (v₀ : Handoff.Ready δ (changes x y) (bid δ N H (Q+Mouth.mass p (S \ E))))
    (k₀ : Journal.PaidAt δ (ask (report x y) n d (segment x)) (bid δ N H (Q+n*d))) :
    Prepared δ x y (fee δ N H Q p S E d) := by
  have j₀ := q.shape.wide
  have h₀ := q.shape.height
  refine ⟨grow v₀ (bid_mono q.log h₀ (Nat.le_add_right ..)),?_,?_,?_⟩
  · rw [d₀,d₂]
    exact k₀.mono (bid_mono q.log h₀ (Nat.add_le_add (Nat.le_add_right ..)
      (Nat.mul_le_mul_right d j₀)))
  · rw [d₂]
    exact bid_ge q.log h₀ ((u₀.trans q.shape.tall).trans
      (le_trans (by rw [mul_add,mul_one]; exact Nat.le_add_left ..)
        (q.base.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))))
  · rw [← Nat.cast_mul,d₀,d₂]
    exact bid_ge q.log h₀ ((Nat.mul_le_mul_right d j₀).trans (Nat.le_add_left ..))


end NR15.Chain
