import NR15.Root.Partition

/-! The current DFS stack and inverse depths of its entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset

abbrev Trail := Stack × Mem ℕ
namespace Trail
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ} {s : Trail}
  {k l u m : ℕ} {r : Mem ℕ}

def fresh : Trail := (Stack.zero,fun _ => 0)
def up (s : Trail) (k : ℕ) : Trail := (s.1.push k,store s.2 k (s.1.1+1))
def down (s : Trail) : Trail := (s.1.pop,store s.2 s.1.top 0)
def fold (s : Trail) (k : ℕ) : Trail := s.down.down.up k
@[simp] theorem up_len (s : Trail) (k : ℕ) : (s.up k).1.1 = s.1.1+1 := rfl
@[simp] theorem up_top (s : Trail) (k : ℕ) : (s.up k).1.top = k := by
  simp [up,Stack.top,Stack.push]
@[simp] theorem down_len (s : Trail) : s.down.1.1 = s.1.1-1 := rfl
theorem up_low (s : Trail) (k : ℕ) (h : u < s.1.1) : (s.up k).1.2 u = s.1.2 u :=
  store_other _ _ h.ne

structure Clean (e : I → ℕ) (r : Mem ℕ) (s : Trail) : Prop where
  active : ∀ i < s.1.1, root e r (s.1.2 i)
  inverse : ∀ i < s.1.1, s.2 (s.1.2 i) = i+1
  stored : ∀ k, s.2 k ≠ 0 → s.2 k ≤ s.1.1 ∧ s.1.2 (s.2 k-1) = k

theorem initial (e : I → ℕ) (r : Mem ℕ) : Clean e r fresh := by
  constructor <;> simp [fresh,Stack.zero]

theorem Clean.top (a : Clean e r s) (n : 0 < s.1.1) : root e r s.1.top :=
  a.active _ (Nat.sub_lt n Nat.one_pos)

theorem Clean.neq (a : Clean e r s) (p : k < s.1.1) (q : l < s.1.1) (d : k ≠ l) :
    s.1.2 k ≠ s.1.2 l := by
  intro y
  have w := a.inverse k p
  rw [y,a.inverse l q] at w
  omega

theorem Clean.up (a : Clean e r s) (q : root e r k) (b : s.2 k = 0) :
    Clean e r (s.up k) := by
  have u : (s.up k).1.2 s.1.1 = k := store_same ..
  constructor
  · intro i m
    rw [up_len] at m
    rcases (Nat.lt_succ_iff.mp m).eq_or_lt with rfl|v
    · rwa [u]
    rw [up_low _ _ v]
    exact a.active _ v
  · intro i m
    rw [up_len] at m
    rcases (Nat.lt_succ_iff.mp m).eq_or_lt with rfl|v
    · rw [u]; exact store_same ..
    have n : s.1.2 i ≠ k := fun e => by
      have h := a.inverse _ v
      rw [e,b] at h
      omega
    rw [up_low _ _ v]
    exact (store_other _ _ n).trans (a.inverse _ v)
  intro i m
  by_cases v : i = k
  · subst i; simp [Trail.up,Stack.push]
  have y : (s.up k).2 i = s.2 i := store_other _ _ v
  rw [y] at m ⊢
  obtain ⟨w,h⟩ := a.stored i m
  rw [up_len,up_low _ _ (by omega)]
  exact ⟨by omega,h⟩

theorem Clean.down (a : Clean e r s) : Clean e r s.down := by
  constructor
  · intro i m; exact a.active i (lt_of_lt_of_le m (Nat.sub_le _ _))
  · intro i m
    rw [down_len] at m
    have d : s.1.2 i ≠ s.1.top := a.neq (l:=s.1.1-1) (by omega) (by omega) m.ne
    exact (store_other _ _ d).trans (a.inverse _ (by omega))
  intro i m
  have v : i ≠ s.1.top := fun h => m (by rw [h]; exact store_same ..)
  have y : s.down.2 i = s.2 i := store_other _ _ v
  rw [y] at m ⊢
  obtain ⟨w,h⟩ := a.stored i m
  have z : s.2 i ≠ s.1.1 := fun u => v (by rw [u] at h; exact h.symm)
  exact ⟨by rw [down_len]; omega,h⟩

end Trail
end NR15.Root.DNS
