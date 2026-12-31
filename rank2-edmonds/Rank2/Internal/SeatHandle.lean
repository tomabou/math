import Rank2.Internal.SeatDecision
import Rank2.Internal.SeatPacket

/-! A reply carries the actual proposed layout, the actual union for
the current stripe, and its address. Enumerate the layout's occupied
slots to record the new domain, and test the stripe boundary on index
wires. No second construction of the proposed layout is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History.Meter
open Internal Forest
open scoped Classical
variable {m p b k i w : ℕ} {I : Type} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {W : Wire} {x : W K}

open Large Large.Flow Layout

def domain (s : Layout m p) : Large.Flow W W (Area m) :=
  (Seat.inspect s (List.finRange p)).runOn (Seat.begin s)

theorem domain_ok (g : Gauge K) (x : W K) (s : Layout m p) :
    Holds (domain s) (height g) x x s.area (8*p) 0 := by
  have hv := Seat.inspect_ok g s (List.finRange p)
  have he : Seat.sites s (List.finRange p) = s.area := by ext i;simp [Seat.sites]
  rw [he,List.length_finRange] at hv
  exact (hv.runOn (Seat.begin_ok g x s).run).weaken (by omega) le_rfl

def cross (t : Handle m) (k : ℕ) : Code W Flag :=
  let r := Code.plus (.number t.hops) (.number 1)
  Frag.both (.le r (.number k)) (.le (.number k) r)

theorem cross_ok (g : Gauge K) (x : W K) (t : Handle m) (k : ℕ) :
    Tests g (cross t k) x (t.hops+1 = k) 12 0 := by
  have hr := (Cost.number g x t.hops).plus (Cost.number g x 1)
  have hk := Cost.number g x k
  exact ((hr.le hk).both (hk.le hr)).iff le_antisymm_iff.symm

def issue (a : Shelf m k) (t : Handle m) (s : Layout m (slots k)) (U : Area m) :
    Large.Flow W W (Handle m) :=
  (domain s).bind fun P =>
    Large.Flow.test (cross t k) (ret ⟨a.size,0,∅,P⟩) (ret ⟨t.key,t.hops+1,U,P⟩)

def issueW (k : ℕ) := 8*slots k + 13

theorem issue_ok (g : Gauge K) (x : W K) (a : Shelf m k) (t : Handle m) (S : Area m) :
    Holds (issue a t (a.proposed t S) (Shelf.piece t S)) (height g)
      x x (a.child t S) (issueW k) 0 := by
  have hp := domain_ok g x (a.proposed t S)
  have ht := cross_ok g x t k
  unfold issue Shelf.child
  by_cases he : t.hops + 1 = k
  · rw [ite_eq_left he]
    exact hp.bind (test_yes (ht.flag true (by simp [he])).run (ret_spec ..))
  rw [ite_eq_right he]
  exact hp.bind (test_no (ht.flag false (by simp [he])).run (ret_spec ..))

end Rank2.Local.History.Meter
