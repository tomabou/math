import Rank2.Online.Address
import Rank2.Dead.Repair

/-! Turn a point test into an explicit list of changed columns. The order of
the full scan is fixed by the dimension. Its result is computed by branches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

def gather (p : Line m → Code W Flag) : List (Line m) → Flow W W (List (Line m))
  | [] => ret []
  | i::r =>
    let v := gather p r
    test (p i) (v.map (List.cons i)) v

def select (p : Line m → Code W Flag) : Flow W W (List (Line m)) :=
  gather p (Online.ordered Finset.univ)

def picked (E : Finset (Line m)) : List (Line m) :=
  (Online.ordered Finset.univ).filter fun e => decide (e ∈ E)

@[simp] theorem picked_mem : e ∈ picked E ↔ e ∈ E := by simp [picked]

@[simp] theorem picked_len : (picked E).length = E.card := by
  have h : (picked E).Nodup := (Online.nodup_ordered _).filter _
  have he : (picked E).toFinset = E := by ext; simp
  exact (List.toFinset_card_of_nodup h).symm.trans (congrArg Finset.card he)

theorem gather_ok {p : Line m → Code W Flag}
    (hp : ∀ e, Tests g (p e) x (e ∈ E) w 0) (r : List (Line m)) :
    Holds (gather p r) (height g) x x (r.filter fun e => decide (e ∈ E)) ((w+1)*r.length) 0 := by
  induction r with
  | nil => exact (ret_spec ..).weaken (Nat.zero_le _) le_rfl
  | cons e r ih =>
    rw [gather,List.filter_cons,List.length_cons,Nat.mul_succ]
    by_cases he : e ∈ E
    · rw [ite_eq_left (decide_eq_true he)]
      exact (test_yes ((hp e).flag true (by simp [he])).run (ih.map (List.cons e))).weaken
        (by omega) le_rfl
    rw [ite_eq_right (by simp [he])]
    exact (test_no ((hp e).flag false (by simp [he])).run ih).weaken (by omega) le_rfl

theorem select_ok {p : Line m → Code W Flag}
    (hp : ∀ e, Tests g (p e) x (e ∈ E) w 0) :
    Holds (select p) (height g) x x (picked E) ((w+1)*(2*m)) 0 := by
  exact (gather_ok hp (Online.ordered Finset.univ)).weaken (by simp [Line,mul_comm]) le_rfl

end Rank2.Local.Delta
