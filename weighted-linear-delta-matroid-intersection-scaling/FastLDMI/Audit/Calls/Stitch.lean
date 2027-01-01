import FastLDMI.Audit.Calls.Receipt
import FastLDMI.TS2.Stitch.Oracle

/-! # Invoking the smaller-dimension solver -/

namespace FastLDMI.Audit.Calls
open Scaling
noncomputable section
set_option maxHeartbeats 200000


open TS2 TS2.Stitch
variable {K : Type} [Field K] {m N i : ℕ}

theorem stitch_query {r : Recursive.Solver m K} (d : r.Deterministic)
    (finish : Close m K) (s : Recursive.Supply r N i)
    {A : Recursive.PairTable m K} (n : Recursive.Legal A) (α : Recursive.Labels m → K)
    (w : Fin m → ℕ) (v : ∀ l, w l ≤ N) :
    Linked r (A,w) 5 (follow (finish α)) (Stitch.query r d finish A α w) := by
  obtain ⟨y,⟨t,e,_⟩,_⟩ := s.run n w v
  refine Linked.through (p:=r) (x:=(A,w)) d (Stitch.empty K m) ⟨y,t,e⟩ (finish α) rfl ?_
  simp only [Stitch.query,Pulse.bind_time,Pulse.join]
  omega

end
end FastLDMI.Audit.Calls
