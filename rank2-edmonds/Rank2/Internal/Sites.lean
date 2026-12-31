import Rank2.Internal.Bundle

/-! Exact slot arithmetic for the three-site search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bundle
open Pencil Transfer
open Bridge

variable {m k : ℕ} {K : Type} [Field K] {s : Support m}
    {a : Left m K} {B : Mid m K} {b : Right m K} {u : Fin m → K}
    {σ : Fin k → Fin m} {v : Fin k → K} {i j r : Fin m}

theorem trio_distinct (hw : Witness a B b u) (hu : Supported (trio r i j) u)
    (hl : Local a B b (trio r i j)) :
    r ≠ i ∧ i ≠ j ∧ j ≠ r := by
  have h (p q : Fin m) (hp : trio r i j p = true) (hq : trio r i j q = true)
      (he : ∀ l, trio r i j l = true → l = p ∨ l = q) : False :=
    hw.not_vanishes hu 0 (hl.vanishes_pair hp hq he 0)
  constructor
  · rintro rfl
    exact h _ _ (trio_one ..) (trio_three ..) (by simp [trio])
  constructor
  · rintro rfl
    exact h _ _ (trio_one ..) (trio_two ..) (by simp [trio])
  · rintro rfl
    exact h _ _ (trio_one ..) (trio_two ..) (by simp [trio])

theorem covers_extend (h : Function.Injective σ) (v : Fin k → K) (i : Fin k) :
    extend σ v (σ i) = v i := by simp [extend,h.eq_iff]

theorem Covers.restore (h : Covers σ s) (hi : Function.Injective σ) (hu : Supported s u) :
    extend σ (u ∘ σ) = u := by
  funext i
  cases he : s i
  · rw [h.on _ i he,hu i he]
  · obtain ⟨p,rfl⟩ := (h i).mp he
    rw [covers_extend hi]; rfl

theorem rotate_site (r i j : Fin m) : Covers (triple i j r) (trio r i j) := by
  rw [← trio_rotate r i j]; exact triple_cover i j r

theorem injective_three (h : r ≠ i ∧ i ≠ j ∧ j ≠ r) :
    Function.Injective (triple r i j) := by
  intro p q hp
  fin_cases p <;> fin_cases q <;> simp [triple] at hp ⊢ <;> grind

theorem shifted_on (hu : Supported (trio r i j) u) (x : K) :
    Supported (trio r i j) (Function.update u r x) :=
  update_supported hu (trio_one ..) x

omit [Field K] in
theorem shifted_trio (u : Fin m → K) (r i j : Fin m) (x : K)
    (h : r ≠ i ∧ i ≠ j ∧ j ≠ r) :
    Function.update u r x ∘ triple r i j = ![x,u i,u j] := by
  funext p
  fin_cases p <;> simp [triple,h.1.symm,h.2.2]

theorem sub_trio (u : Fin m → K) (r i j : Fin m) (x : K)
    (h : r ≠ i ∧ i ≠ j ∧ j ≠ r) :
    (u - spike r x) ∘ triple i j r = ![u i,u j,u r-x] := by
  funext p
  fin_cases p <;> simp [triple,spike_apply,h.1.symm,h.2.2]

theorem test_on (h : Covers σ s) (hi : Function.Injective σ) (hu : Supported s u) :
    Witness a B b u ↔ Witness (subL σ a) (subB σ B) (subR σ b) (u ∘ σ) := by
  rw [← witness_iff,h.restore hi hu]

theorem test_update (hu : Supported (trio r i j) u) (h : r ≠ i ∧ i ≠ j ∧ j ≠ r) (x : K) :
    Witness a B b (Function.update u r x) ↔
      Witness (subL (triple r i j) a) (subB (triple r i j) B) (subR (triple r i j) b)
        ![x,u i,u j] := by
  rw [test_on (triple_cover r i j) (injective_three h) (shifted_on hu x),shifted_trio _ _ _ _ _ h]

theorem test_sub (hu : Supported (trio r i j) u) (h : r ≠ i ∧ i ≠ j ∧ j ≠ r) (x : K) :
    Witness a B b (u - spike r x) ↔
      Witness (subL (triple i j r) a) (subB (triple i j r) B) (subR (triple i j r) b)
        ![u i,u j,u r-x] := by
  rw [test_on (rotate_site r i j) (injective_three ⟨h.2.1,h.2.2,h.1⟩)
    (supported_sub hu (spike_supported (trio_one ..) _)),sub_trio _ _ _ _ _ h]

end Rank2.Internal.Bundle
