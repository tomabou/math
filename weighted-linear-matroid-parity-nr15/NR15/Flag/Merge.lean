import NR15.Run.Compile
import NR53.Magnitude
import NR53.PaidLoop

/-! Comparison sorting for unbounded signed prices. The work of
the merge procedure depends only on lengths, never on the prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


abbrev State := (ℕ × ℕ) × Mem ℕ

def Up (q : Mem ℤ) (x : Mem ℕ) (a b : ℕ) :=
  ∀ i j, a ≤ i → i ≤ j → j < b → q (x i) ≤ q (x j)

def Within (x g : Mem ℕ) (a b i : ℕ) :=
  ∃ j, a ≤ j ∧ j < b ∧ g j = x i

def step (q : Mem ℤ) (x : Mem ℕ) (a b c t : ℕ) (z : State) : State :=
  let i := z.1.1
  let j := z.1.2
  if decide (i < b) && (decide (c ≤ j) || decide (q (x i) ≤ q (x j))) then
    ((i+1,j),store z.2 (a+t) (x i))
  else
    ((i,j+1),store z.2 (a+t) (x j))

def walk (q : Mem ℤ) (x : Mem ℕ) (a b c : ℕ) (g : Mem ℕ) :=
  scan ((a,b),g) (step q x a b c)

structure Progress (q : Mem ℤ) (x : Mem ℕ) (a b c : ℕ) (g : Mem ℕ)
    (t : ℕ) (z : State) : Prop where
  left : a ≤ z.1.1 ∧ z.1.1 ≤ b
  right : b ≤ z.1.2 ∧ z.1.2 ≤ c
  size : z.1.1 + z.1.2 = a+b+t
  outside : ∀ j, j < a ∨ a+t ≤ j → z.2 j = g j
  up : Up q z.2 a (a+t)
  lower : ∀ k, a ≤ k → k < a+t → ∀ i, z.1.1 ≤ i → i < b → q (z.2 k) ≤ q (x i)
  upper : ∀ k, a ≤ k → k < a+t → ∀ i, z.1.2 ≤ i → i < c → q (z.2 k) ≤ q (x i)
  seen : ∀ i, (a ≤ i ∧ i < z.1.1) ∨ (b ≤ i ∧ i < z.1.2) → Within x z.2 a (a+t) i
  fromSource : ∀ k, a ≤ k → k < a+t → Within z.2 x a c k

namespace Progress
variable {z : State}

theorem begin (u : a ≤ b) (v : b ≤ c) :
    Progress q x a b c g 0 ((a,b),g) := by
  constructor
  · exact ⟨le_rfl,u⟩
  · exact ⟨le_rfl,v⟩
  · rfl
  · exact fun _ _ => rfl
  · intro _ _ _ _ _; omega
  all_goals simp
  all_goals intro k h w; exact (w.not_ge h).elim

theorem add (h : Progress q x a b c g t z)
    (pick : (k = z.1.1 ∧ k < b ∧ i = k+1 ∧ j = z.1.2) ∨
      (k = z.1.2 ∧ k < c ∧ i = z.1.1 ∧ j = k+1))
    (l : ∀ t, z.1.1 ≤ t → t < b → q (x k) ≤ q (x t))
    (r : ∀ t, z.1.2 ≤ t → t < c → q (x k) ≤ q (x t)) :
    Progress q x a b c g (t+1) ((i,j),store z.2 (a+t) (x k)) := by
  have p := h.left
  have d := h.right
  have e := h.size
  constructor
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · intro m u
    exact (store_other _ _ (show m ≠ a+t by omega)).trans (h.outside m (by omega))
  · intro m n ma mn nt
    dsimp only
    by_cases y : m = n
    · rw [y]
    rw [store_other _ _ (show m ≠ a+t by omega)]
    by_cases s : n = a+t
    · rw [s,store_same]
      rcases pick with p₀|p₀
      · exact h.lower _ ma (by omega) k (by omega) p₀.2.1
      exact h.upper _ ma (by omega) k (by omega) p₀.2.1
    rw [store_other _ _ s]
    exact h.up m n ma mn (by omega)
  · intro m ma mt n ni nb
    dsimp only at ni ⊢
    by_cases s : m = a+t
    · rw [s,store_same]; exact l n (by omega) nb
    rw [store_other _ _ s]
    exact h.lower m ma (by omega) n (by omega) nb
  · intro m ma mt n ni nb
    dsimp only at ni ⊢
    by_cases s : m = a+t
    · rw [s,store_same]; exact r n (by omega) nb
    rw [store_other _ _ s]
    exact h.upper m ma (by omega) n (by omega) nb
  · intro m t₀
    dsimp only at t₀
    by_cases s : m = k
    · subst m; exact ⟨_,by omega,by omega,store_same _ _ _⟩
    obtain ⟨n,y,f,a⟩ := h.seen m (by omega)
    exact ⟨n,y,by omega,(store_other _ _ f.ne).trans a⟩
  intro m ma mt
  by_cases s : m = a+t
  · subst m; exact ⟨k,by omega,by omega,(store_same _ _ _).symm⟩
  obtain ⟨n,y,f,a⟩ := h.fromSource m ma (by omega)
  exact ⟨n,y,f,a.trans (store_other _ _ s).symm⟩

end Progress
end NR15.Flag.Merge
