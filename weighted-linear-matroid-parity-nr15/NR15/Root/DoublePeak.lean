import NR15.Root.DraftStock

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

structure PairPeak (X : Finset ℕ) (a b : Col F) (k : ℕ) : Prop where
  row : k ∈ normal X
  nonzero : a k ≠ 0 ∨ b k ≠ 0
  ends : Ends (normal X) a b k

theorem double_peak (p : Parent X a₀ i) (q : Parent X b₀ j)
    (r : Present (normal X) b₀) : PairPeak X a₀ b₀ (max i j) := by
  have m (x) (u : x ∈ normal X) (l : max i j < x) : a₀ x = 0 ∧ b₀ x = 0 := by
    rcases mem_insert.mp u with d|d
    · omega
    exact ⟨p.2 _ d ((le_max_left ..).trans_lt l),q.2 _ d ((le_max_right ..).trans_lt l)⟩
  refine ⟨?_,?_,m⟩
  · by_cases t : max i j = 0
    · rw [t]; exact mem_insert_self ..
    rcases max_choice i j with h|h
    · rw [h] at t ⊢; exact mem_insert_of_mem (p.1 t).1
    rw [h] at t ⊢; exact mem_insert_of_mem (q.1 t).1
  by_cases t : max i j = 0
  · obtain ⟨x,u,n⟩ := r
    have l : x = max i j := by
      by_contra e
      exact n (m _ u (by omega)).2
    exact .inr (l ▸ n)
  rcases max_choice i j with h|h
  · rw [h] at t ⊢; exact .inl (p.1 t).2
  rw [h] at t ⊢; exact .inr (q.1 t).2

variable (a₁ : PairPeak X a₀ b₀ k)
include a₁

theorem PairPeak.swap : PairPeak X b₀ a₀ k :=
  ⟨a₁.row,a₁.nonzero.symm,fun _ m t => (a₁.ends _ m t).symm⟩

theorem PairPeak.unique (q : PairPeak X a₀ b₀ i) : k = i := by
  by_contra e
  rcases Ne.lt_or_gt e with t|t
  · exact q.nonzero.elim (fun w => w (a₁.ends _ q.row t).1) (fun w => w (a₁.ends _ q.row t).2)
  exact a₁.nonzero.elim (fun w => w (q.ends _ a₁.row t).1) (fun w => w (q.ends _ a₁.row t).2)

theorem PairPeak.shift (v : Vanish (normal X) (a₀ - ρ • b₀)) :
    b₀ k ≠ 0 ∧ ρ = a₀ k / b₀ k := by
  have s : a₀ k = ρ * b₀ k := sub_eq_zero.mp (v _ a₁.row)
  have t : b₀ k ≠ 0 := by
    intro y
    have e := a₁.nonzero
    rw [s,y,mul_zero] at e
    simp at e
  exact ⟨t,(eq_div_iff t).mpr s.symm⟩

omit a₁ in
theorem straight_peak (e : Aim X a₀ b₀ i) : PairPeak X a₀ b₀ i :=
  ⟨e.top.1,.inl e.top.2.1,fun _ m l => ⟨e.top.2.2 _ m l,e.zero _ m l.le⟩⟩

omit a₁ in
theorem loan_peak (e : Aim X b₀ (a₀ - ρ • b₀) i) : PairPeak X a₀ b₀ i := by
  refine ⟨e.top.1,.inr e.top.2.1,?_⟩
  intro j m l
  have q := e.top.2.2 j m l
  exact ⟨by simpa [q] using e.zero j m l.le,q⟩

end NR15.Root.Index
