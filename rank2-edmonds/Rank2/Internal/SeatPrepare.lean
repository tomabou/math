import Rank2.Contact.Plan

/-! A fresh restriction for querying the small transpose station. Building
its slot list belongs to each call, including calls at the final witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round
open Forest Layout
variable {m q h : ℕ} {S : Area m} {K : Type} [Field K] [DecidableEq K]
  {W : Wire} {L : Type*} {V : L → Wire} {g : Gauge K} {x : W K}

def prepare (q : ℕ) (S : Area m) (k : Layout m q → Flow W V) : Flow W V :=
  (takeFlow (Seat.placeAll (Layout.empty m q) S)).bind k

theorem prepare_ok {k : Layout m q → Flow W V} {P : ∀ i, V i K → ℝ → Prop}
    (hS : S.card ≤ q) (hf : Pays g (k (pad q S)) x
      (fun i y t => P i y (Seat.allowance q + t)) h) :
    Pays g (prepare q S k) x P h := by
  have ht := Pays.take (P:=fun s y t => s = pad q S ∧ y = x ∧ t = Seat.allowance q)
    (Seat.placeAll_ok g x (Layout.empty m q) hS) ⟨rfl,rfl,rfl⟩
  apply (ht.weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact hf

end Rank2.Local.Round
