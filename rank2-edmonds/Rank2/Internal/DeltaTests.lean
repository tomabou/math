import Rank2.Internal.DeltaMask

/-! Constant-work activity predicates using two low-degree live
bits, a record tag, and an optional skip bit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

def awake (p : Code W (Mask m)) (i : Fin m) : Code W Flag :=
  Frag.either (.atIdx p (i,0)) (.atIdx p (i,1))

theorem awake_ok {p : Code W (Mask m)} (hp : Cost g p x (bits C.live) 0 0) (i : Fin m) :
    Tests g (awake p i) x (i ∉ C.dead) 6 0 := by
  apply ((read_ok hp (i,0)).either (read_ok hp (i,1))).iff
  rw [Route.dead_eq]
  simp [Fin.forall_fin_two]
  tauto

def active (u : Cover m) (p : Code W (Mask m)) (e : Line m) : Code W Flag :=
  match u.recs e with
  | none => .flag false
  | some o => awake p o.ends.l.1

theorem active_ok {p : Code W (Mask m)} (hp : Cost g p x (bits u.route.live) 0 0) (e : Line m) :
    Tests g (active u p e) x (e ∈ u.active) 6 0 := by
  unfold active
  cases he : u.recs e with
  | none => exact Tests.make ((Cost.flag g x false).weaken (by decide) le_rfl) (by simp [he])
  | some o => exact (awake_ok hp o.ends.l.1).iff (Page.at_active he).symm

def old (u : Cover m) (p t : Code W (Mask m)) (e : Line m) : Code W Flag :=
  Frag.both (active u p e) (Frag.opposite (.atIdx t e))

theorem old_ok {p t : Code W (Mask m)} (hp : Cost g p x (bits u.route.live) 0 0)
    (ht : Cost g t x (bits E) 0 0) (e : Line m) :
    Tests g (old u p t e) x (e ∈ u.active \ E) 12 0 :=
  ((active_ok hp e).both (read_ok ht e).opposite).iff Finset.mem_sdiff.symm

end Rank2.Local.Delta
