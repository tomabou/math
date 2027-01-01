import FastLDMI.Pulse.Core

/-! # Executing indexed instructions in increasing order -/
namespace FastLDMI.Pulse
variable {A : Type} {k n : ℕ}

/-- The loop variable is the depth of this recursion, with its
bound proof erased. Only one copy of the state is needed. -/
def steps (x : A) (p : Fin k → A → Pulse A) : (t : ℕ) → (t ≤ k) → Pulse A
  | 0,_ => do
    let _ ← ref 0
    ref x
  | t+1,h => do
    let y ← steps x p t (Nat.le_of_succ_le h)
    let i ← ref (⟨t,h⟩ : Fin k)
    let z ← p i y
    let _ ← plus t 1
    ref z

theorem steps_zero (x : A) (p : Fin k → A → Pulse A) :
    (steps x p 0 (Nat.zero_le _)).val = x := rfl

theorem steps_succ (x : A) (p : Fin k → A → Pulse A) (i : Fin k) :
    (steps x p (i.val+1) i.isLt).val =
    (p i (steps x p i.val i.isLt.le).val).val := by rw [steps]; rfl

theorem steps_le (x : A) {p : Fin k → A → Pulse A} (v : ∀ i a, (p i a).time ≤ n)
    {t : ℕ} (h : t ≤ k) : (steps x p t h).time ≤ 3 + t*(n+9) := by
  induction t with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ t ih =>
    rw [steps,Nat.succ_mul]
    simp only [bind_time,ref_time,ref_val,plus]
    have a := ih (Nat.le_of_succ_le h)
    have b := v ⟨t,h⟩ (steps x p t (Nat.le_of_succ_le h)).val
    omega

theorem steps_induction (x : A) (p : Fin k → A → Pulse A) (R : ℕ → A → Prop)
    (b : R 0 x) (v : ∀ (i : Fin k) a, R i a → R (i.val+1) (p i a).val)
    {t : ℕ} (h : t ≤ k) : R t (steps x p t h).val := by
  induction t with
  | zero => exact b
  | succ t ih =>
    rw [steps_succ _ _ (⟨t,h⟩ : Fin k)]
    exact v ⟨t,h⟩ _ (ih (Nat.le_of_succ_le h))

end FastLDMI.Pulse
