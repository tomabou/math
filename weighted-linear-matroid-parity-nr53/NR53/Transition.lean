import NR53.Frame

/-! W.0 and W.10. Isolating a single transition. The incoming basis is
certified only for the previous *working* costs. The induction below runs
the very program witnessing the transition, also on the last digit. -/
set_option autoImplicit false
namespace NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

def before (j : Pass F) := frame j.1 j.2.val
def after (j : Pass F) := frame j.1 (j.2.val+1)
def old (j : Pass F) (a : Carry F) :=
  markedCost (before j).weight ((before j).decode a.2.1)

theorem next_gap (j : Pass F) (a : Carry F) (i : Fin (before j).pairs) :
    2*old j a i ≤ 4*(after j).weight i ∧
      4*(after j).weight i ≤ 2*old j a i + 12 := by
  have h := frame_gap j.1 j.2.val j.2.isLt
    (fun t : Fin (before j).pairs => decide (t ∈ (before j).decode a.2.1)) i
  unfold old markedCost before after at *
  omega

def initial (j : Pass F) (a : Carry F) (v : ℕ) :=
  Stamp.entry (p := (after j).pairs) (prices (after j) a) v

def charges (j : Pass F) (a : Carry F) := Extra.pay (extra a) (after j).weight

theorem initial_valid {j : Pass F} {a : Carry F} (ok : Invariant (before j) a) (v : ℕ) :
    (initial j a v).valid (physical (after j) a) (charges j a) :=
  Stamp.feasible ok v (fun i => (next_gap j a i).1)

end NR53.Phase
