import Rank2.Large.Test
import Rank2.Large.Interface
import Mathlib.Data.Finset.Card

/-! Scans collecting all addresses passing a predicate. The resulting
list is in a fixed enumeration order, including when the predicate
refers to earlier pivot masks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Flow
open Finset Run
variable {W : Wire} {I K : Type} [Fintype I] [Field K] [DecidableEq K] {h : K → ℕ} {x : W K}
  {p : I → Code W Flag} {w H : ℕ} {P : I → Prop}

def gather (p : I → Code W Flag) : List I → Flow W W (List I)
  | [] => ret []
  | i::l => test (p i)
    ((gather p l).bind fun r => note (.addr i) (i::r))
    (gather p l)

theorem gather_spec [DecidablePred P] (hp : ∀ i, Tests (p i) h x (P i) w H) (l : List I) :
    Holds (gather p l) h x x (l.filter (fun i => decide (P i))) (l.length*(w+2)) H := by
  induction l with
  | nil =>
    rw [gather,List.filter_nil]; exact (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    rw [gather,List.length_cons,Nat.succ_mul]
    by_cases he : P i
    · simp [he]
      have hn : Meets ((Code.addr i : Code W _).run h x) i 1 0 := ⟨rfl,le_rfl,le_rfl⟩
      exact Holds.weaken (test_yes ((hp i).yes he)
        (Holds.bind ih (note_spec hn _))) (by omega) (by omega)
    · simp [he]
      exact Holds.weaken (test_no ((hp i).no he) ih) (by omega) (by omega)

variable [DecidableEq I]

def collect (p : I → Code W Flag) := gather p univ.toList

def order (S : Finset I) := univ.toList.filter fun i => decide (i ∈ S)

theorem collect_spec {S : Finset I} (hp : ∀ i, Tests (p i) h x (i ∈ S) w H) :
    Holds (collect p) h x x (order S) (Fintype.card I*(w+2)) H := by
  simpa only [collect,order,length_toList,card_univ] using gather_spec hp univ.toList

@[simp] theorem order_finset (S : Finset I) : (order S).toFinset = S := by
  ext; simp [order]

@[simp] theorem order_length (S : Finset I) : (order S).length = S.card := by
  have hh : (order S).Nodup := (nodup_toList _).filter _
  simpa using (List.toFinset_card_of_nodup hh).symm

/-- The collected list can be stored as-is. The projected finset is only its
membership view, so eliminating duplicates requires no second pass. -/
theorem order_nodup (S : Finset I) : (order S).Nodup := (nodup_toList _).filter _

theorem order_view (S : Finset I) : (⟨order S,order_nodup S⟩ : Finset I) = S := by
  ext i
  change i ∈ order S ↔ i ∈ S
  simp [order]

end Rank2.Large.Flow
