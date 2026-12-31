import Rank2.Device.Indices.Widths
import Rank2.OnlineLocal.Bag

/-! Radix trees in the local stage. Every threshold and each offset
remaining after the prefix already read fits in the ambient width. -/
set_option autoImplicit false
namespace Rank2.Device.Indices.Radix
open Online Online.Address OnlineLocal.Sparse

variable {d b i n k : ℕ} {l : List ℕ}

/-- Indices and comparisons on the common path of `Node.read` and
`Node.edit`. A right turn subtracts the threshold. -/
def Short (b : ℕ) : List ℕ → ℕ → Prop
  | [], i => i.size ≤ b
  | k :: l, i => k.size ≤ b ∧ i.size ≤ b ∧
      (if i < k then Short b l i else Short b l (i-k))

theorem short (hl : ∀ k ∈ l, k.size ≤ b) (hi : i.size ≤ b) : Short b l i := by
  induction l generalizing i with
  | nil => exact hi
  | cons k l ih =>
    rw [Short]
    refine ⟨hl _ (.head _),hi,?_⟩
    have ht := fun j (hj : j ∈ l) => hl j (.tail _ hj)
    split
    · exact ih ht hi
    · exact ih ht ((Nat.size_le_size (Nat.sub_le _ _)).trans hi)

theorem cut_lt (hk : k ∈ cuts d) : k < 2^d := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [pow_succ]
    have h := Nat.two_pow_pos d
    cases hk with
    | head => omega
    | tail _ hk => have := ih hk; omega

theorem cut_bound (n : ℕ) : 2^(levels n) ≤ 2*(n+1) := by
  rw [levels,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))

theorem fill_step (n u : ℕ) (h : u ≤ n+1) :
    (u+u).size ≤ n.size+2 :=
  (finite_sum_size u u _ ((Nat.size_le_size h).trans (succ_size _))
    ((Nat.size_le_size h).trans (succ_size _)))

theorem thresholds_bits (k n : ℕ) (hk : k ∈ (thresholds n).val) :
    k.size ≤ n.size+1 := by
  rw [(thresholds_ok n).1] at hk
  have hh := (cut_lt hk).trans_le (cut_bound n)
  rw [Nat.size_le,pow_succ]
  have := Nat.lt_size_self n
  omega

theorem path {I : Type} [Address I] (i : I) :
    Short ((span I).size+1) (thresholds (span I)).val (key i) :=
  short (fun _ hk => thresholds_bits _ _ hk)
    ((key_size i).trans (Nat.le_succ _))

/-- Unlike the general enumeration fee, a Bag explicitly carries
the inclusion of its finite set in the given ambient address space. -/
theorem count {I : Type} [Address I] [DecidableEq I] (s : OnlineLocal.Bag I) :
    s.count.size ≤ (span I).size := by
  let f : ↥s.view → Fin (span I) := fun i => ⟨key i.val,Address.lt i.val⟩
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (Address.inj (congrArg Fin.val h))
  have ht := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_coe,s.card] at ht
  exact Nat.size_le_size ht

end Rank2.Device.Indices.Radix
