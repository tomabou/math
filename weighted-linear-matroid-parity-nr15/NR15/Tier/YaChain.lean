import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Commute.Defs
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Filtered
open Classical
variable {T : Type*} [Monoid T]
  {u v : ℕ → T} {A B : ℕ → Prop} {R : ℕ → ℕ → Prop} {k l m n : ℕ}

def chain (u : ℕ → T) (A : ℕ → Prop) : ℕ → T
  | 0 => 1
  | k+1 => chain u A k * if A k then u k else 1

@[simp] theorem empty (u : ℕ → T) (A : ℕ → Prop) : chain u A 0 = 1 := rfl

theorem taken (h : A k) : chain u A (k+1) = chain u A k * u k := by
  rw [chain,ite_eq_left h]

theorem skipped (h : ¬ A k) : chain u A (k+1) = chain u A k := by
  rw [chain,ite_eq_right h,mul_one]


theorem vacant (h : ∀ k < m, ¬ A k) : chain u A m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [skipped (h _ (Nat.lt_succ_self _)),ih (fun _ t => h _ (Nat.lt_succ_of_lt t))]

theorem same (h : ∀ k < m, A k ↔ B k) : chain u A m = chain u B m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chain,chain,ih (fun _ t => h _ (Nat.lt_succ_of_lt t))]
    simp [h _ (Nat.lt_succ_self _)]

theorem rotate (e : A k) (g : k < m)
    (h : ∀ l, k < l → l < m → A l → Commute (u k) (u l)) :
    chain u A m = chain u (fun i => A i ∧ i ≠ k) m * u k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases (show k = m ∨ k < m by omega) with rfl|s
    · have b : ¬ (A k ∧ k ≠ k) := fun p => p.2 rfl
      rw [taken e,skipped b,same (B:=fun i => A i ∧ i ≠ k)
        (fun i v => ⟨fun r => ⟨r,(show i ≠ k by omega)⟩,And.left⟩)]
    have t := ih s (fun _ x y => h _ x (Nat.lt_succ_of_lt y))
    by_cases b : A m
    · rw [taken b,taken (A:=fun i => A i ∧ i ≠ k) ⟨b,(show m ≠ k by omega)⟩,t,
        mul_assoc,mul_assoc,(h _ s (Nat.lt_succ_self _) b).eq]
    rw [skipped b,skipped (A:=fun i => A i ∧ i ≠ k) (fun h => b h.1),t]

theorem reorder
    (w : ∀ k < m, A k → ∃ l < n, B l ∧ R k l)
    (d : ∀ l < n, B l → ∃ k < m, A k ∧ R k l)
    (e : ∀ k l, R k l → u k = v l)
    (a : ∀ k l h, R k l → R k h → l = h)
    (b : ∀ k l h, R k l → R h l → k = h)
    (p : ∀ k l i j, R k l → R i j → i < k → l < j → Commute (v l) (v j)) :
    chain u A m = chain v B n := by
  induction m generalizing B with
  | zero =>
    exact (vacant (u:=v) (fun l g h => by obtain ⟨k,t,_⟩ := d l g h;omega)).symm
  | succ m ih =>
    by_cases g : A m
    · obtain ⟨l,t,y,z⟩ := w m (Nat.lt_succ_self _) g
      have c : ∀ j, l < j → j < n → B j → Commute (v l) (v j) := by
        intro j x h f
        obtain ⟨i,u',_,r⟩ := d j h f
        exact p _ _ _ _ z r (lt_of_le_of_ne (Nat.le_of_lt_succ u')
          (fun h => by subst i;exact (show l ≠ j by omega) (a _ _ _ z r))) x
      rw [taken g,rotate y t c,e _ _ z]
      congr 1
      apply ih
      · intro k r h
        obtain ⟨j,b₁,f,u'⟩ := w k (Nat.lt_succ_of_lt r) h
        exact ⟨j,b₁,⟨f,fun j₀ => (show k ≠ m by omega) (b _ _ _ (j₀ ▸ u') z)⟩,u'⟩
      intro j r h
      obtain ⟨k,k₀,f,u'⟩ := d j r h.1
      exact ⟨k,lt_of_le_of_ne (Nat.le_of_lt_succ k₀)
        (fun t => by subst k;exact h.2 (a _ _ _ u' z)),f,u'⟩
    rw [skipped g]
    apply ih (fun k r => w k (Nat.lt_succ_of_lt r))
    intro j r h
    obtain ⟨k,k₀,f,u'⟩ := d j r h
    exact ⟨k,lt_of_le_of_ne (Nat.le_of_lt_succ k₀) (fun t => g (t ▸ f)),f,u'⟩

end NR15.Filtered
