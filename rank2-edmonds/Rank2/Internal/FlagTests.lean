import Rank2.Internal.BagMeasure

/-! Read-only queries to the measured boundary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.FlagTests
open Cut Frag
open Rank2.Prime (Edge)
open Bag (Live)

variable {K : Type} [Field K] [DecidableEq K] {m : ℕ}
    {g : Gauge K} {f p : Fin m → Fin m} {W : Cells m K}

def diff (u t : Fin m) : Code (Flags m) Flag := different (.seq .fst .snd) u t
def adj (u t : Fin m) : Code (Flags m) Flag :=
  .atIdx (.atIdx (.seq .fst .fst) u) t
def test (u t : Fin m) : Code (Flags m) Flag :=
  .atIdx (.atIdx (.seq .snd .snd) u) t
def hot (t : Fin m) : Code (Flags m) Flag :=
  .atIdx (.seq (.seq .snd .fst) .fst) t

variable (g : Gauge K) (W : Cells m K) (f p : Fin m → Fin m)

theorem diff_ok (u t : Fin m) : Tests g (diff u t) (flags W f p) (f u ≠ f t) 18 12 :=
  different_ok ((Cost.fst (D := Both (Info m) (Edges m)) (B := Network m)
    (y := (flags W f p).1) (h := 0) (g := g) (low_flags g W f p).1 (flags W f p).2).right) u t

theorem adj_ok (u t : Fin m) : Tests g (adj u t) (flags W f p) (Edge W u t) 4 12 := by
  have h := Cost.fst (D := Both (Info m) (Edges m)) (B := Network m)
    (y := (flags W f p).1) (h := 0) (g := g) (low_flags g W f p).1 (flags W f p).2
  exact (at_mask (S := {x | Edge W u x}) (h.left.get u) t).weaken le_rfl (by decide)

theorem test_ok (u t : Fin m) : Tests g (test u t) (flags W f p) (Check W f p u t) 4 12 := by
  have h := Cost.snd (B := Both (Info m) (Edges m)) (A := Network m)
    (y := (flags W f p).2) (h := 0) (g := g) (flags W f p).1 (low_flags g W f p).2
  exact (at_mask (S := {x | Check W f p u x}) (h.right.get u) t).weaken le_rfl (by decide)

theorem hot_ok (u : Fin m) :
    Tests g (hot u) (flags W f p) (Live (Edge W) f u) 2 12 := by
  have h := Cost.snd (B := Both (Info m) (Edges m)) (A := Network m)
    (y := (flags W f p).2) (h := 0) (g := g) (flags W f p).1 (low_flags g W f p).2
  exact (at_mask (S := {x | Live (Edge W) f x}) h.left.left u).weaken le_rfl (by decide)

def warm (d : Bool) (u : Fin m) : Code (Flags m) Flag :=
  if d then hot u else .flag true

theorem warm_ok (d : Bool) (u : Fin m) :
    Tests g (warm d u) (flags W f p) (d = true → Live (Edge W) f u) 2 12 := by
  cases d
  · exact ⟨true,(Cost.flag g _ _).weaken (by decide) (by decide),by simp⟩
  exact (hot_ok g W f p u).iff (by simp)

def bad (d : Bool) (u t : Fin m) : Code (Flags m) Flag :=
  both (diff u t) (both (warm d u) (opposite (test u t)))

theorem bad_ok (d : Bool) (u t : Fin m) :
    Tests g (bad d u t) (flags W f p) (Bad W f p d u t) 30 12 :=
  (diff_ok g W f p u t).both ((warm_ok g W f p d u).both (test_ok g W f p u t).opposite)

def fault (x : Fin m × Fin m) : Code (Flags m) Flag :=
  both (hot x.2) (bad true x.1 x.2)

theorem fault_ok (x : Fin m × Fin m) :
    Tests g (fault x) (flags W f p)
      (Live (Edge W) f x.2 ∧ Bad W f p true x.1 x.2) 34 12 :=
  (hot_ok g W f p x.2).both (bad_ok g W f p true x.1 x.2)

def blocked (d : Bool) (t : Fin m) : Code (Flags m) Flag :=
  both (opposite (hot t)) (opposite (every fun u => opposite (bad d u t)))

theorem blocked_ok (d : Bool) (t : Fin m) :
    Tests g (blocked d t) (flags W f p) (Blocked W f p d t) (m*34+9) 12 := by
  have h := (hot_ok g W f p t).opposite.both
    (Tests.every fun u => (bad_ok g W f p d u t).opposite).opposite
  rw [Fintype.card_fin] at h
  exact (h.iff (Q := Blocked W f p d t) (by simp only [Blocked,not_forall,not_not])).weaken
    (by omega) le_rfl

def row (d : Bool) (t : Fin m) (v : Fin m × Fin m) : Code (Flags m) Flag :=
  let u := v.1
  let k := v.2
  both (bad d u t) (both (adj k u)
    (both (diff k t) (both (warm d k) (test k t))))

theorem row_ok (d : Bool) (t : Fin m) (v : Fin m × Fin m) :
    Tests g (row d t v) (flags W f p) (Row W f p d t v.1 v.2) 66 12 :=
  (bad_ok g W f p d v.1 t).both ((adj_ok g W f p v.2 v.1).both
    ((diff_ok g W f p v.2 t).both ((warm_ok g W f p d v.2).both (test_ok g W f p v.2 t))))

end Rank2.Internal.Sack.FlagTests
