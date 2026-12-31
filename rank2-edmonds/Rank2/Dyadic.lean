import Rank2.Leaf

/-! Four recursive calls of half the side length. The height allowance
depends on the original size N, not the depth. The choices of programs are
independent of the field, the data and their bit lengths. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim

def SquareTable (w : ℕ → ℕ) (C : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S],
    Fintype.card I ≤ n → Fintype.card J ≤ n → Fintype.card S ≤ n →
    ∃ p : MM.Product I J S, MM.Valid p (w n) (C*n)

variable {w : ℕ → ℕ} {C n : ℕ}

theorem SquareTable.kit (h : SquareTable w C) (hn : 0 < n)
    {I J : Type} [Fintype I] [Fintype J]
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    ∃ k : Kit I J, ∀ N : ℕ, n ≤ N → k.Valid (w n) (C*N) := by
  obtain ⟨p,hp⟩ := h n hn _ _ _ hi hi hj
  obtain ⟨q,hq⟩ := h n hn _ _ _ hi hj hi
  obtain ⟨r,hr⟩ := h n hn _ _ _ hj hi hi
  refine ⟨⟨p,q,r⟩,fun N hN => ?_⟩
  have hh := Nat.mul_le_mul_left C hN
  exact ⟨hp.weaken le_rfl hh,hq.weaken le_rfl hh,hr.weaken le_rfl hh⟩

def recurrence (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 18
  | t+1 =>
    let n := 2^(t+1)
    4*recurrence w t + 520*(n*n) + 24*w n + 3

theorem dyadic (h : SquareTable w C) (t : ℕ) :
    ∃ (T : Type) (_ : Fintype T), Fintype.card T = 2^t ∧
      ∃ p : Solve T T, ∀ N : ℕ, 2^t ≤ N → ∀ b : ℕ,
        Correct p (recurrence w t) N b (C*N) := by
  induction t with
  | zero =>
    exact ⟨Unit,inferInstance,by simp,leaf,fun _ _ _ => leaf_correct⟩
  | succ t ih =>
    obtain ⟨T,ft,ht,p,hp⟩ := ih
    let n : ℕ := 2^(t+1)
    have hn : 0 < n := by unfold n; positivity
    have hd : Fintype.card (T ⊕ T) = n := by
      unfold n
      rw [Fintype.card_sum,ht,pow_succ, mul_two]
    have hi : Fintype.card T ≤ n := by rw [← hd,Fintype.card_sum]; omega
    obtain ⟨k,hk⟩ := h.kit hn hi hi
    obtain ⟨l,hl⟩ := h.kit hn hi hd.le
    refine ⟨T ⊕ T, inferInstance,hd, splitRows l (flipCode (splitRows k p)),?_⟩
    intro N hN b
    have h₀ := hp N (ht.ge.trans (hi.trans hN)) b
    have h₁ := split_correct (hk N hN) ⟨hn,hd.le,hi,hN⟩ h₀
    have h₂ := flip_correct h₁ hn hd.le hi
    have h₃ := split_correct (hl N hN) ⟨hn,hd.le,hd.le,hN⟩ h₂
    refine h₃.weaken ?_
    rw [recurrence]
    change 2 * (2 * recurrence w t + 156 * (n*n) + 8 * w n + 1 + 26 * (n*n)) +
      156 * (n*n) + 8 * w n + 1 ≤ 4 * recurrence w t + 520 * (n*n) + 24 * w n + 3
    omega

end Rank2.Elim
