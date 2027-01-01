import FastLDMI.Global.Cache.Dock
import FastLDMI.Audit.Harvest.Scalar

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def same (m n : ℕ) : Replay (Cache.same m n) :=
  link (le m n) fun a =>
  link (le n m) fun b =>
  both a b

/-- The dependent cast changes only the type of an existing reference.
It follows a successful runtime comparison of the two scalar widths. -/
def take (n : ℕ) (z : Cargo T I K) : Replay (Cache.take n z) := by
  unfold Cache.take
  refine option z (fun _ => literal none) ?_
  intro x
  refine branch (same x.1 n) ?_ (fun _ => literal none)
  intro e
  exact link (reference x.2) (fun p => retag (some (e ▸ p)))

theorem same_time (m n : ℕ) : (Cache.same m n).time = 11 := by
  simp only [Cache.same,Pulse.bind_time,Pulse.le,Pulse.both,Pulse.test_time,
    Pulse.ref_time,ite_self]

theorem take_empty (n : ℕ) :
    (take n (none : Cargo T I K)).act.Emits none 4 := ⟨rfl,rfl⟩

theorem take_hit (x : Cache.Dock T I K n) :
    (take n (Cache.stored x)).act.Emits (some x) 20 := by
  obtain ⟨a,b⟩ := (take n (Cache.stored x)).ok
  refine ⟨a.trans (Cache.take_ok x).1,b.trans ?_⟩
  simp only [Cache.take,Cache.stored,Pulse.cases]
  rw [(Pulse.branch_yes (rfl : n=n)).2,same_time]
  rfl

theorem take_miss {m : ℕ} (x : Cache.Dock T I K m) (h : m ≠ n) :
    (take n (Cache.stored x)).act.Emits none 18 := by
  obtain ⟨a,b⟩ := (take n (Cache.stored x)).ok
  refine ⟨a.trans ?_,b.trans ?_⟩
  · simp only [Cache.take,Cache.stored,Pulse.cases]
    rw [(Pulse.branch_no h).1]
    rfl
  simp only [Cache.take,Cache.stored,Pulse.cases]
  rw [(Pulse.branch_no h).2,same_time]
  rfl

end
end FastLDMI.Audit.DemandTrace
