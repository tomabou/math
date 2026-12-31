import NR53.GrowShelf
import NR53.ArmInsert

/-! Unseen flags are needed only for real input names. Blossom
updates never invalidate one of these flags. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

def clearLine (v : Mem Bool) (x y : ℕ) := store (store v x false) y false
def unseen (s : UMP.HI.State V F) (x : V) := !s.known x && !s.labeled x

omit [Field F] [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem bank_diff (bank : c.Bank) (m : z ∈ c.input) (i : ℕ) (u : Bool) : z ≠ c.reserve i u :=
  fun e => bank.outside _ _ (e ▸ m)

omit [DecidableEq F] in
theorem clear_grow (bank : c.Bank) (inj : Function.Injective e) {flags : Mem Bool}
    (ready : ∀ z ∈ c.input, flags (e z) = unseen s z)
    (x y : V) (k : ℕ) (b : Bool) (i : V) (m : i ∈ c.input) :
    clearLine flags (e y) (e (c.mate y)) (e i) = unseen (c.discover s k x y b) i := by
  by_cases a : i = c.mate y
  · cases b <;> simp [clearLine,a,unseen,discover,instant,UMP.HI.State.join,lower,store_same]
  by_cases l : i = y
  · rw [clearLine,store_other _ _ (inj.ne a),l,store_same]
    cases b <;> simp [unseen,discover,instant,
      UMP.HI.State.join,lower,UMP.HI.State.pivot,UMP.HI.Config.prepare,UMP.HI.Config.pair]
  rw [clearLine,store_other _ _ (inj.ne a),store_other _ _ (inj.ne l),ready i m]
  have n (u : Bool) : (i == c.reserve s.used u) = false := by simpa using bank_diff bank m s.used u
  have az : (i == c.mate y) = false := by simpa using a
  have lz : (i == y) = false := by simpa using l
  cases b <;> simp [unseen,discover,instant,UMP.HI.State.join,lower,
    UMP.HI.State.pivot,UMP.HI.Config.prepare,UMP.HI.Config.pair,make,n,az,lz]

omit [Fintype V] [DecidableEq F] in
theorem known_install (r : c.Route s x y f) (paths : V → List V) (ret : Option (V × V))
    (same : entrances t f.arms = entrances s f.arms)
    (h : unseen t z = unseen s z) :
    unseen (t.install c (t.batch c f) paths ret) z = unseen s z := by
  by_cases hz : z ∈ t.batch c f
  · have m := (batch_in _ _ _ _).mp hz
    rw [same] at m
    have l := r.known z (f.contains s (in_entrances.mp m).1)
    simp [unseen,UMP.HI.State.install,l,hz]
  · simpa [unseen,UMP.HI.State.install,hz] using h

omit [DecidableEq F] in
theorem keep_reuse (r : c.Route s x y f) (k : ℕ) :
    unseen (c.reuse s k x y f) z = unseen s z :=
  known_install (t := s) r (s.armsPath f x y) none rfl rfl

omit [DecidableEq F] in
theorem keep_insert (bank : c.Bank) (r : c.Route s x y f) (sp : c.Space s) (i : V)
    (m : i ∈ c.input) (k : ℕ) (z : V) :
    unseen (c.insertArm s k x y f (c.step s f z)) i = unseen s i := by
  let d := c.step s f z
  have h : unseen (s.pivot d) i = unseen s i := by
    have n (a : Bool) : (i == c.reserve s.used a) = false := by simpa using bank_diff bank m s.used a
    simp [unseen,UMP.HI.State.pivot,d,make,n]
  exact known_install r (s.pivot d |>.armsPath f x y) (some (z,d.bud)) (pivot_ready r sp z) h

end NR53.Ordinary.HI
