import FastLDMI.Tier.Pass.Split

/-! # Metered descent with indexed loop invariants -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Pulse
noncomputable section
variable {I A B : Type} {m n k : ℕ} {i j : Fin k}
    {f g t : Fin k → A → A} {s : Fin k → B → B} {p q : Fin k → Prop}


def descend (p : Fin k → A → Pulse A) : (j : ℕ) → j ≤ k → A → Pulse A
  | 0,_,x => do
    let _ ← ref 0
    ref x
  | j+1,h,x => do
    let v ← minus (j+1) 1
    let i ← ref (⟨j,h⟩ : Fin k)
    let y ← p i x
    let _ ← ref v
    descend p j (Nat.le_of_succ_le h) y

theorem paid {p : Fin k → A → Pulse A} (d : m ≤ k) (R : ℕ → A → B → Prop)
    (s : Fin k → B → B) (cost : Fin k → ℕ)
    (z : ∀ (i : Fin k) x y, R (i.val+1) x y → R i (p i x).val (s i y) ∧ (p i x).time+11 ≤ cost i)
    (x : A) (y : B) (a : R m x y) :
    R 0 (descend p m d x).val (down s m d y) ∧
      (descend p m d x).time ≤ 3 + ∑ i ∈ Stream.setOf k m, cost i := by
  induction m generalizing x y with
  | zero =>
    rw [Stream.set_zero,sum_empty]
    exact ⟨a,le_rfl⟩
  | succ j ih =>
    let i : Fin k := ⟨j,d⟩
    obtain ⟨u,h⟩ := z i x y a
    obtain ⟨v,g⟩ := ih i.isLt.le _ _ u
    rw [descend,down_step _ i,Stream.sum_step _ i]
    simp only [bind_val,bind_time,ref_val,ref_time,minus]
    refine ⟨v,?_⟩
    dsimp only [i] at h g ⊢
    omega

theorem charged {p : Fin k → A → Pulse A} (R : ℕ → A → B → Prop)
    (s : Fin k → B → B) (cost : Fin k → ℕ)
    (z : ∀ (i : Fin k) x y, R (i.val+1) x y → R i (p i x).val (s i y) ∧ (p i x).time+11 ≤ cost i)
    (x : A) (y : B) (a : R k x y) :
    R 0 (descend p k le_rfl x).val (down s k le_rfl y) ∧
      (descend p k le_rfl x).time ≤ 3 + ∑ i, cost i := by
  simpa only [Stream.set_all] using paid (le_refl k) R s cost z x y a

end
end FastLDMI.Tier.Pass
