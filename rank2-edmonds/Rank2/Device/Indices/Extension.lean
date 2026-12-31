import Rank2.Device.Indices.Base
import Rank2.OnlineExtension.Settle
import Rank2.OnlineTower.Depth
import Rank2.OnlineTower.Arrays

/-! Counter widths at the finite-field boundary. The additive span
saturates after one multiplication beyond the required alphabet size.
The quadratic tower truncates its alphabet at every single step. -/
set_option autoImplicit false
namespace Rank2.Device.Indices.Extension
open Online Online.Address OnlineExtension.Span

variable {d m n p q k : ℕ} {K : Type}

section
variable [Field K] [Fact p.Prime] [DecidableEq K] {s : Pool K p d}

/-- Even the last successful insertion stores at most p*d. -/
theorem insert (x : K) (hs : s.card ≤ p*d) : (s.insert x).val.card ≤ p*d := by
  rw [Pool.insert]
  split
  · rename_i h
    dsimp only
    split
    · exact hs
    · exact Nat.mul_le_mul_left _ h.le
  · exact hs

theorem sweep (f : Fin n → K) (i : ℕ) (hi : i ≤ n)
    (s : Run (Pool K p d)) (hs : s.val.card ≤ p*d) :
    (Pool.sweep f i hi s).val.card ≤ p*d := by
  induction i generalizing s with
  | zero => exact hs
  | succ i ih =>
    rw [Pool.sweep]
    exact ih _ _ (insert _ hs)

omit [Fact p.Prime] [DecidableEq K] in
theorem visit {U : Type} (f : U → Pool K p d → Run (Pool K p d))
    (hf : ∀ i t, t.card ≤ p*d → (f i t).val.card ≤ p*d)
    (L : List U) (hs : s.card ≤ p*d) :
    (Pool.visit f L s).val.card ≤ p*d := by
  induction L generalizing s with
  | nil => exact hs
  | cons i _ ih => exact ih (hf i s hs)

theorem pairs (L : List (K × K)) (hs : s.card ≤ p*d) :
    (Pool.pairs L s).val.card ≤ p*d := by
  unfold Pool.pairs
  refine visit _ ?_ _ hs
  intro x s₀ h
  refine visit _ ?_ _ h
  intro y s₁ ht
  exact insert (x.1*y.1) ht

theorem settle (k : ℕ) (hs : s.card ≤ p*d) :
    (Pool.settle k s).val.card ≤ p*d := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    rw [Pool.settle]
    split
    · exact hs
    · simp only [chain]
      split
      · exact pairs _ hs
      exact ih (pairs _ hs)

theorem process (hp : p < d) (B : Buf m K) :
    let s := (Pool.process p d B).val
    s.card.size ≤ 2*d.size ∧ s.count ≤ d.size + 2 := by
  have h : (Pool.empty K p d).card ≤ p*d :=
    Nat.mul_pos (Fact.out : p.Prime).pos (Nat.zero_lt_of_lt hp)
  have hg : (Pool.gather p d B).val.card ≤ p*d := by
    unfold Pool.gather
    exact sweep _ _ _ _ (insert _ h)
  have hh := mul_size p d
  have := Nat.size_le_size hp.le
  exact ⟨(Nat.size_le_size (settle d hg)).trans (by omega),
    (Pool.process p d B).val.bound.trans (limit_le d)⟩

end

theorem area (m : ℕ) :
    (Pool.area m).size ≤ 2*m.size+6 := by
  have h := mul_size m 2
  rw [show (2:ℕ).size=2 from rfl] at h
  refine (mul_size 3 _).trans ?_
  rw [show (3:ℕ).size=2 from rfl]
  have := mul_size (m*2) (m*2)
  omega

theorem extension_step (h : q ≤ d) :
    (q*q).size ≤ 2*d.size ∧ (min d (q*q)).size ≤ d.size := by
  have := Nat.size_le_size h
  exact ⟨(mul_size _ _).trans (by omega),Nat.size_le_size (min_le_left ..)⟩

/-- The degree contribution of a tower with this much fuel is linear
in the bit length of the alphabet size. -/
theorem degree (hk : k ≤ (OnlineTower.depth d).val) :
    2^k ≤ 2*(d.size+2) := by
  rw [(OnlineTower.depth_ok _).val] at hk
  refine (Nat.pow_le_pow_right (by decide) hk).trans ?_
  rw [pow_succ']
  exact Nat.mul_le_mul_left _
    ((Nat.pow_log_le_self 2 (show limit d ≠ 0 by unfold limit;omega)).trans
      (limit_le d))

theorem tower_entry (m : ℕ) (i j : Line m) :
    (OnlineTower.Seed.vectorIndex m (i,j)).val.size ≤ 2*m.size+4 := by
  refine (Nat.size_le_size (OnlineTower.Seed.vectorIndex m (i,j)).isLt.le).trans
    ((mul_size _ _).trans ?_)
  have h := mul_size m 2
  rw [show (2:ℕ).size=2 from rfl] at h
  omega

end Rank2.Device.Indices.Extension
