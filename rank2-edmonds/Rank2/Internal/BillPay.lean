import Rank2.Internal.BillSet
import Rank2.Front.Roster

/-! Materialize all three sets in a payment. The new request is a
singleton, so putting it at the front never copies the pending queue. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round
open Large Large.Flow Internal History
variable {m : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]

def book (u : Roster m) (f : Jobs m) : Flow W W (Roster m) :=
  (Book.merge false u.tasks.used f.used).bind fun used =>
    (Book.merge false u.tasks.skip f.skip).bind fun skip =>
      (Book.merge true u.held f.used).map fun held =>
        let requests := match f.requests with
          | [] => u.tasks.requests
          | w::_ => w :: u.tasks.requests
        ⟨⟨used, skip, requests⟩,held,u.saved⟩

theorem book_ok (g : Gauge K) (x : W K) (u : Roster m) (f : Jobs m)
    (hf : f.requests.length = 1) :
    Holds (book u f) (height g) x x (u.pay f) (84*m) 0 := by
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hf
  unfold book
  rw [hw]
  have hu : u.pay f = ⟨⟨u.tasks.used ∪ f.used, u.tasks.skip ∪ f.skip,
      w :: u.tasks.requests⟩,u.held \ f.used,u.saved⟩ := by simp [Roster.pay, Jobs.add, hw]
  rw [hu]
  exact ((Book.merge_ok g x false u.tasks.used f.used).bind
    (f:=fun used => (Book.merge false u.tasks.skip f.skip).bind fun skip =>
      (Book.merge true u.held f.used).map fun held =>
      Roster.mk ⟨used,skip,w :: u.tasks.requests⟩ held u.saved)
    ((Book.merge_ok g x false u.tasks.skip f.skip).bind
      (f:=fun skip => (Book.merge true u.held f.used).map fun held =>
        Roster.mk ⟨u.tasks.used ∪ f.used,skip,w :: u.tasks.requests⟩ held u.saved)
      ((Book.merge_ok g x true u.held f.used).map fun held =>
        Roster.mk ⟨u.tasks.used ∪ f.used,u.tasks.skip ∪ f.skip,w :: u.tasks.requests⟩
          held u.saved))).weaken (by simp [Line]; omega) le_rfl

end Rank2.Local.Round
