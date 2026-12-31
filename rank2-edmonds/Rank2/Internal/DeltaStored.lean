import Rank2.Internal.DeltaList

/-! Detect new equations from the two occupancy bits of each record. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

def present (u : Cover m) (e : Line m) : Code W Flag :=
  .flag (u.recs e).isSome

theorem present_ok (g : Gauge K) (x : W K) (u : Cover m) (e : Line m) :
    Tests g (present u e) x (e ∈ u.stored) 1 0 :=
  Tests.make (Cost.flag g x _) (by simp [Option.isSome_iff_ne_none])

def fresh (u u' : Cover m) : Flow W W (List (Line m)) :=
  select fun e => Frag.both (present u' e) (Frag.opposite (present u e))

theorem fresh_ok (g : Gauge K) (x : W K) (u u' : Cover m) :
    Holds (fresh u u') (height g) x x (picked (u'.stored \ u.stored)) (14*m) 0 := by
  have hp := select_ok (E:=u'.stored \ u.stored) (fun e =>
    ((present_ok g x u' e).both (present_ok g x u e).opposite).iff Finset.mem_sdiff.symm)
  exact hp.weaken (by omega) le_rfl

end Rank2.Local.Delta
