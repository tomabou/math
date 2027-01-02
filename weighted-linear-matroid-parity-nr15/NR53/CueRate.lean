import NR53.CueSource

/-! The same multiplier charges building both queues, replay and the net change of the order-tree potential. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Cue
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}

def charge (h k : ℕ) := 16*(k+1)*perInsert h

theorem charge_le {h a b : ℕ} (u : a ≤ 2*k) (w : b ≤ k) :
    Log.Renew.scanBill h k + Log.Renew.amount h a b ≤ charge h k := by
  have t := Nat.mul_le_mul_left (k+1) (Log.access_le h)
  have q := Nat.mul_le_mul_right (perInsert h) (show k+1+5*(a+b+1) ≤ 16*(k+1) by omega)
  rw [add_mul] at q
  exact (Nat.add_le_add_right t _).trans q

theorem combine {u v a b s z C : ℕ}
    (t : u ≤ C*a) (q : v + C*z ≤ C*(b+s)) (f : a+b ≤ l) :
    u+v + C*z ≤ C*(l+s) := by
  rw [add_assoc]
  refine (Nat.add_le_add t q).trans ?_
  rw [← mul_add,← add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right f _)

theorem scale {p : Code F Log.Renew.Batch Log.Book} {C K : ℕ}
    (t : Log.Renew.Works p C) (u : C ≤ K) : Log.Renew.Works p K := by
  intro z es h l
  obtain ⟨r,k⟩ := t z es h l
  exact ⟨r,k.trans (Nat.mul_le_mul_right _ u)⟩

end NR53.Reserve.Cue
