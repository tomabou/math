import Rank2.Device.Indices.Keys
import Rank2.Stack

set_option autoImplicit false
namespace Rank2.Device.Indices
open Online Online.Address

theorem width_size (m : ℕ) : (width m).size ≤ m.size+1 := by
  rw [width,Nat.add_comm]
  exact succ_size _

theorem scaled_size {v a m : ℕ} (h : v ≤ a*width m) :
    v.size ≤ m.size+1+a.size :=
  (Nat.size_le_size h).trans ((mul_size a (width m)).trans (by
    have := width_size m
    omega))

theorem line (m : ℕ) : Dense (Line m) := (Dense.fin m).mul (Dense.fin 2)

theorem line_key (m : ℕ) (i : Line m) : (key i).size ≤ m.size+2 :=
  (key_size _).trans (product_size (Fin m) (Fin 2))

theorem log_size (n : ℕ) : Nat.log 2 n ≤ n.size := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  exact Nat.le_of_lt (Nat.lt_size.mpr (Nat.pow_log_le_self 2 h.ne'))

theorem limit_le (n : ℕ) : limit n ≤ n.size+2 :=
  Nat.add_le_add_right (log_size _) _

theorem card_span (I : Type) [Fintype I] [Address I] : Fintype.card I ≤ span I := by
  let f : I → Fin (span I) := fun i => ⟨key i,Address.lt i⟩
  have hf : Function.Injective f := fun _ _ h => Address.inj (congrArg Fin.val h)
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin _)

theorem bounded_power {n x e p : ℕ} (hx : x ≤ n) (he : e ≤ p) :
    (x^e).size ≤ p*n.size + 1 :=
  (pow_size _ _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul he (Nat.size_le_size hx)) _)

end Rank2.Device.Indices
