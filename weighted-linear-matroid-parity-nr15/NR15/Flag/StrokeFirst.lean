import NR53.BranchedMeasure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

/-- Repricing the two ends by nonnegative integer increments. -/
def shifted (X : I → I → ℤ → Prop) (u : I → ℕ) (i j : I) (q : ℤ) :=
  X i j (q - 2*(u i + (u j:ℤ)))

def clean (X : I → I → ℤ → Prop) (u : I → ℕ) (t : ℕ) :=
  ∀ i j, i ≠ j → ∀ q, shifted X u i j q → 2*(t:ℤ) ≤ q

/-- Only comparisons at the first tight instant are required. The other
units can be raised before a hypothetical walk to isolate any fixed pair. -/
structure First (X Y : I → I → ℤ → Prop) (M : ℕ) : Prop where
  swap : ∀ i j, i ≠ j → ∀ q, X i j q → X j i q
  left : ∀ i j, i ≠ j → ∀ q, X i j q → 0 ≤ q ∧ q % 2 = 0
  right : ∀ i j, i ≠ j → ∀ q, Y i j q → 0 ≤ q ∧ q % 2 = 0
  meet : ∀ u t, t ≤ M → clean X u t → ∀ i j, i ≠ j →
    (shifted X u i j (2*(t:ℤ)) ↔ shifted Y u i j (2*(t:ℤ)))

theorem least {P : ℤ → Prop} (f : ∀ x, P x → 0 ≤ x) (a : P q) :
    ∃ d, d ≤ q ∧ P d ∧ ∀ y, P y → d ≤ y := by
  have b : ∃ k : ℕ, P k := ⟨q.toNat,by simpa [Int.toNat_of_nonneg (f _ a)] using a⟩
  have l (y : ℤ) (s : P y) : (Nat.find b:ℤ) ≤ y := by
    have e := f y s
    have h := Nat.find_min' b (show P (y.toNat:ℤ) by rwa [Int.toNat_of_nonneg e])
    exact (Int.ofNat_le.mpr h).trans (Int.toNat_of_nonneg e).le
  exact ⟨_,l q a,Nat.find_spec b,l⟩

namespace First
variable (h : First X Y M)
include h

theorem at_min (d : i ≠ j) (v : 0 ≤ q ∧ q % 2 = 0) (r : q ≤ 2*(M:ℤ))
    (a : ∀ y, X i j y → q ≤ y) :
    X i j q ↔ Y i j q := by
  let z (k : I) := if k = i ∨ k = j then 0 else M
  let t := q.toNat / 2
  have l : t ≤ M := by unfold t; omega
  have b : (2:ℤ)*t = q := by unfold t; omega
  have u : clean X z t := by
    intro x y e d' f
    rw [b]
    have g := h.left _ _ e _ f
    unfold shifted at f
    by_cases x₀ : x = i ∨ x = j
    · by_cases y₀ : y = i ∨ y = j
      · simp only [z,ite_eq_left x₀,ite_eq_left y₀,Nat.cast_zero,add_zero,mul_zero,sub_zero] at f
        rcases x₀ with rfl|rfl <;> rcases y₀ with rfl|rfl
        · contradiction
        · exact a _ f
        · exact a _ (h.swap _ _ e _ f)
        contradiction
      have v : z y = M := ite_eq_right y₀
      omega
    have v : z x = M := ite_eq_right x₀
    omega
  have e := h.meet z t l u i j d
  simpa only [shifted,b,z,true_or,or_true,ite_true,Nat.cast_zero,add_zero,mul_zero,sub_zero] using e

theorem forward (d : i ≠ j) (r : q ≤ 2*(M:ℤ)) (a : X i j q) :
    ∃ y, y ≤ q ∧ Y i j y := by
  obtain ⟨x,c,b,l⟩ := least (fun y s => (h.left i j d y s).1) a
  exact ⟨x,c,(h.at_min d (h.left i j d x b) (c.trans r) l).mp b⟩

theorem backward (d : i ≠ j) (r : q ≤ 2*(M:ℤ)) (a : Y i j q) :
    ∃ x, x ≤ q ∧ X i j x := by
  by_contra! l
  exact (l q le_rfl) ((h.at_min d (h.right _ _ d _ a) r
    (fun y b => le_of_not_gt fun s => l y s.le b)).mpr a)

theorem advance (d : i ≠ j) (r : q ≤ 2*(M:ℤ)) (a : shifted X u i j q) :
    ∃ y, y ≤ q ∧ shifted Y u i j y := by
  obtain ⟨y,b,g⟩ := h.forward d (q:=q-2*(u i+(u j:ℤ))) (by omega) a
  refine ⟨y+2*(u i+(u j:ℤ)),by omega,?_⟩
  rwa [shifted,add_sub_cancel_right]

theorem retreat (d : i ≠ j) (r : q ≤ 2*(M:ℤ)) (a : shifted Y u i j q) :
    ∃ x, x ≤ q ∧ shifted X u i j x := by
  obtain ⟨x,b,g⟩ := h.backward d (q:=q-2*(u i+(u j:ℤ))) (by omega) a
  refine ⟨x+2*(u i+(u j:ℤ)),by omega,?_⟩
  rwa [shifted,add_sub_cancel_right]

theorem clear (l : t ≤ M) (v : clean Y u t) : clean X u t := by
  intro i j d q a
  by_contra! q'
  obtain ⟨y,b,g⟩ := h.advance d (by omega) a
  exact q'.not_ge ((v _ _ d _ g).trans b)

end First

end NR15.Flag.Stroke
