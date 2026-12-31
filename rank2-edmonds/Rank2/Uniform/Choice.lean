import Rank2.CheckRank.Strategy
import Rank2.Uniform.Rate

/-! Search for the smallest common multiplier and degree. The proof
of termination is erased. No constants from real asymptotic estimates
are used by the search. -/
set_option autoImplicit false
namespace Rank2.Synth
variable {s c k n p m : ℕ} {full : Bool}

def enough (s n p m : ℕ) (full : Bool) (k : ℕ) : Bool :=
  (strategy n p m full ((tune s k).work n p m full) ((tune s k).limit n p m)).isSome

def Covered (s : ℕ) := ∃ c, 0 < c ∧ (tune s c).Total

theorem termination (hs : Covered s) (n p m : ℕ) (full : Bool) :
    ∃ k, enough s n p m full k = true := by
  obtain ⟨k,_,hk⟩ := hs
  exact ⟨k,strategy_iff.mpr (hk n p m full)⟩

def best (hs : Covered s) (n p m : ℕ) (full : Bool) : ℕ :=
  Nat.find (termination hs n p m full)

def setting (hs : Covered s) (n p m : ℕ) (full : Bool) : Config :=
  tune s (best hs n p m full)

theorem setting_ok (hs : Covered s) (n p m : ℕ) (full : Bool) :
    Succeeds n p m full ((setting hs n p m full).work n p m full)
      ((setting hs n p m full).limit n p m) :=
  strategy_iff.mp (Nat.find_spec (termination hs n p m full))

def make (hs : Covered s) (n p m : ℕ) (full : Bool) : Solver n p m :=
  build (setting_ok hs n p m full)

def allowance (hs : Covered s) (n p m : ℕ) (full : Bool) : ℕ :=
  Normal.budget ((setting hs n p m full).work n p m full) m

theorem best_le (hs : Covered s) (hc : (tune s c).Total) (n p m : ℕ) (full : Bool) :
    best hs n p m full ≤ c :=
  Nat.find_min' (termination hs n p m full) (strategy_iff.mpr (hc n p m full))

end Rank2.Synth
