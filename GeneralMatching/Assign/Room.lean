import GeneralMatching.Assign.Exchange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
補題 3,6. 未被覆回数を列挙せず、全ての切断に対する容量条件で保持する。
後の計数で必要なのは、指定集合内で十分多くの成分を空けられることだけである。
-/
namespace GM
open Finset
noncomputable section

def Room (A B : Nodes) (R : Link) (L : ℕ) (m : ℕ → ℕ) :=
  ∀ S ⊆ A, ∀ J ⊆ B, Trapped B R S J → (∑ j ∈ J, m j) + L*S.card ≤ L*J.card

variable {A B H S J : Nodes} {R : Link} {m : ℕ → ℕ} {L : ℕ}

theorem Assign.room {f} (h : Assign A B R f) (L : ℕ) :
    Room A B R L (fun _ => 0) := by
  intro S hs J _ trapped
  simp only [Finset.sum_const_zero,zero_add]
  apply Nat.mul_le_mul_left
  exact card_le_card_of_injOn f
    (fun i hi => trapped i hi _ (h.maps _ (hs hi)) (h.edge _ (hs hi))) (h.inj.mono hs)

theorem Room.nonempty (h : Room A B R L m) (pos : 0 < L) : ∃ f, Assign A B R f := by
  apply Assign.hall
  intro S hs J hj tr
  have le := h S hs J hj tr
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left ..) le) pos

theorem Room.free (h : Room A B R L m) (pos : 0 < L) (sub : H ⊆ B) :
    ∃ f, Assign A B R f ∧ ∑ j ∈ H, m j ≤ L*(vacant A B f ∩ H).card := by
  obtain ⟨f,S,J,ok,hs,sub',hj,trap,eq⟩ := Assign.many (h.nonempty pos) sub
  have v := h S hs J hj trap
  rw [←eq,Nat.mul_add] at v
  exact ⟨f,ok,(sum_le_sum_of_subset sub').trans (Nat.le_of_add_le_add_right v)⟩

/-- Integer capacities may be certified after multiplying everything by a common factor. -/
theorem Room.unscale {k : ℕ} (hk : 0 < k)
    (h : Room A B R (k*L) (fun j => k*m j)) : Room A B R L m := by
  intro S hs J hj tr
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_add,Finset.mul_sum,←Nat.mul_assoc,←Nat.mul_assoc]
  exact h S hs J hj tr

end
end GM
