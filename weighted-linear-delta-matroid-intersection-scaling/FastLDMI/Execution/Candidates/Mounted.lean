import FastLDMI.Execution.Candidates.Priority
import FastLDMI.Tier.Forced.Pick

/-! # Use the counter before testing an old pivot -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Tier Tier.Traverse Tier.Stream

variable {V : Type} [DecidableEq V]

def mounted (z : K → Bool) (pos : 0 < n) (t : Policy) (r : Axis V) (e : V ≃ Fin n)
    (D : Finset (Fin n)) (F : Jobs V K k) (α : Fin k) (q : Fin n → ℤ) (x : Fin n → K) := do
  let i ← Pulse.invoke (scan z pos q x).result
  Pass.visit true t r e D F (Forced.oldHub e) α i

variable [Field K] [DecidableEq K] {z : K → Bool}

theorem mounted_eq (h : ZeroOracle z) (pos : 0 < n) (t : Policy) (r : Axis V)
    (e : V ≃ Fin n) (D : Finset (Fin n)) (F : Jobs V K k) (α : Fin k)
    (q : Fin n → ℤ) (x : Fin n → K) :
    mounted z pos t r e D F α q x = Forced.choose pos t r e D F α q x := by
  rw [mounted,Forced.choose,scan_eq h]

end
end FastLDMI.Candidates
