import FastLDMI.Pulse.Rule

/-!
# Repeating an operation with a decreasing integer invariant

The counter bound is data of the program. The amortized potential and
rank are specifications of reachable states, never inputs to the loop.
-/
namespace FastLDMI.Pulse
variable {A B : Type} {p : A → Pulse (B ⊕ A)} {x : A} {k n : ℕ}

def loop (p : A → Pulse (B ⊕ A)) : ℕ → A → Pulse (B ⊕ A)
  | 0,x => do
    let _ ← ref 0
    ref (Sum.inr x)
  | k+1,x => do
    let m ← minus (k+1) 1
    let y ← p x
    view y (fun t => ref (Sum.inl t)) (fun a => do
      let _ ← ref m
      loop p k a)

theorem loop_exhausted (p : A → Pulse (B ⊕ A)) (x : A) :
    (loop p 0 x).val = .inr x ∧ (loop p 0 x).time = 3 := by
  rw [loop]; exact ⟨rfl,rfl⟩

theorem loop_break {t : B} (h : (p x).val = .inl t) (k : ℕ) :
    (loop p (k+1) x).val = .inl t ∧ (loop p (k+1) x).time = (p x).time+11 := by
  rw [loop]
  simp only [bind_time,bind_val,minus,h,view,Sum.elim_inl,ref_val,ref_time,true_and]
  omega

theorem loop_next {a : A} (h : (p x).val = .inr a) (k : ℕ) :
    (loop p (k+1) x).val = (loop p k a).val ∧
      (loop p (k+1) x).time = (p x).time+12+(loop p k a).time := by
  rw [loop]
  simp only [bind_time,bind_val,minus,h,view,Sum.elim_inr,ref_time,true_and]
  omega

def Finished (Q : B → Prop) (r : B ⊕ A) := ∃ b, r = .inl b ∧ Q b

structure Pays (p : A → Pulse (B ⊕ A)) (I : A → Prop) (Q : B → Prop)
    (rank potential : A → ℕ) : Prop where
  exit : ∀ x, I x → ∀ t, (p x).val = .inl t → Q t ∧ (p x).time + 11 ≤ potential x
  step : ∀ x, I x → ∀ y, (p x).val = .inr y →
    I y ∧ rank y < rank x ∧ (p x).time+12+potential y ≤ potential x

variable {I : A → Prop} {Q : B → Prop} {rank potential : A → ℕ}

theorem Pays.run (c : Pays p I Q rank potential) (b : I x) (h : rank x < k) :
    (loop p k x).Ensures (Finished Q) (potential x) := by
  induction k generalizing x with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    cases e : (p x).val with
    | inl t =>
      obtain ⟨a,l⟩ := c.exit x b t e
      obtain ⟨s,u⟩ := loop_break e k
      exact ⟨⟨t,s,a⟩,u.le.trans l⟩
    | inr y =>
      obtain ⟨a,l,u⟩ := c.step x b y e
      have w := ih a (by omega)
      obtain ⟨v,t⟩ := loop_next e k
      exact ⟨v.symm ▸ w.1, t.le.trans ((Nat.add_le_add_left w.2 _).trans u)⟩

theorem Pays.uniform {cost : ℕ} (exit : ∀ x, I x → ∀ t, (p x).val = .inl t →
    Q t ∧ (p x).time ≤ cost) (step : ∀ x, I x → ∀ y, (p x).val = .inr y →
    I y ∧ rank y < rank x ∧ (p x).time ≤ cost) :
    Pays p I Q rank (fun x => (rank x+1)*(cost+12)) := by
  constructor
  · intro x b t e
    obtain ⟨a,c⟩ := exit x b t e
    exact ⟨a,(by omega : (p x).time+11 ≤ cost+12).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  intro x b y e
  obtain ⟨a,l,u⟩ := step x b y e
  refine ⟨a,l,?_⟩
  rw [Nat.succ_mul (rank x)]
  have := Nat.mul_le_mul_right (cost+12) (show rank y+1 ≤ rank x from l)
  omega

end FastLDMI.Pulse
