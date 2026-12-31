import Rank2.Internal.YardTape
import Rank2.Large.Test

/-! One pass over the original coordinates with branch labels recording
the same insertions as the three tables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}
variable {u : Buckets m}

def zero (e : Line m) : Code (Tape m) Flag := .isZero (.atIdx (.seq .arg .fst) e)

def step (C : Route m) (u : Buckets m) (i : Fin m) : Flow (Tape m) (Tape m) (Buckets m) :=
  let insertAt (j : Fin m) := exec (push i j) (add u i j)
  test (zero (i,0)) (test (zero (i,1)) (ret u) (insertAt (C.root (i,1)).1))
    (insertAt (C.root (i,0)).1)

theorem step_ok (hv : H.Valid) (hw : ∀ r, height g (H.wt r) ≤ h)
    (hu : Ready H.toRoute L u) (hi : i ∉ L) :
    Holds (step H.toRoute u i) (height g) (tape H.wt u) (tape H.wt (put H.toRoute u i))
      (put H.toRoute u i) 21 h := by
  have hz (e : Line m) : Large.Tests (zero e) (height g) (tape H.wt u) (H.wt e = 0) 3 h :=
    Large.Tests.zero (((current hw u).left.get e).run)
  have hx (j : Fin m) := exec_spec (push_ok hw (hu.fresh hi j)).run (add u i j)
  unfold step put
  split
  next he => exact (test_no ((hz _).no ((hv.nz _).mpr he)) (hx _)).weaken (by decide) (by omega)
  next h₀ =>
    have hm := (hz _).yes (hv.dead h₀)
    split
    next he =>
      exact (test_yes hm (test_no ((hz _).no ((hv.nz _).mpr he)) (hx _))).weaken (by decide) (by omega)
    next h₁ =>
      exact (test_yes hm (test_yes ((hz _).yes (hv.dead h₁)) (ret_spec ..))).weaken
        (by decide) (by omega)

def load (C : Route m) : List (Fin m) → Flow (Tape m) (Tape m) (Buckets m)
  | [] => ret (empty m)
  | i::r => (load C r).bind fun u => step C u i

theorem load_ok (hv : H.Valid) (hw : ∀ r, height g (H.wt r) ≤ h)
    (hs : H.toRoute.Split) (hl : L.Nodup) :
    Holds (load H.toRoute L) (height g) (tape H.wt (empty m)) (tape H.wt (place H.toRoute L))
      (place H.toRoute L) (21*L.length) h := by
  induction L with
  | nil => exact (ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i r ih =>
    obtain ⟨hi,hr⟩ := List.nodup_cons.mp hl
    rw [load,place,List.length_cons,Nat.mul_succ]
    exact ((ih hr).bind (step_ok hv hw (place_ok hs hr) hi)).weaken le_rfl (by omega)

end Rank2.Local.Round.Yard
