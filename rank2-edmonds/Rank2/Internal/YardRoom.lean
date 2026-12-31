import Rank2.Contact.Plan

/-! Check one more potential insertion against the prescribed capacity.
The current length is initialized by the component scan. A successful
growth always adds exactly one new coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}

def room (k : ℕ) (S : Area m) {W : Wire} : Forest.Flow W (fun _ : Bool => W) :=
  takeFlow (test (.le (.plus (.number S.card) (.number 1)) (.number (k^2)))
    (ret true) (ret false))

theorem room_ok {W : Wire} (g : Gauge K) (x : W K) (k : ℕ) (S : Area m) :
    Pays g (room k S) x
      (fun i y c => i = decide (S.card < k^2) ∧ y = x ∧ c = 6) h := by
  have ht := ((Cost.number g x S.card).plus (Cost.number g x 1)).le (Cost.number g x (k^2))
  by_cases he : S.card < k^2
  · have hm := (ht.flag true (by simp [he])).run
    apply Pays.take ((test_yes (q:=ret false) hm (ret_spec true _ _)).weaken le_rfl (Nat.zero_le _))
    exact ⟨by simp [he],rfl,by norm_num⟩
  have hm := (ht.flag false (by simp [he])).run
  apply Pays.take ((test_no (p:=ret true) hm (ret_spec false _ _)).weaken le_rfl (Nat.zero_le _))
  exact ⟨by simp [he],rfl,by norm_num⟩

end Rank2.Local.Round.Yard
