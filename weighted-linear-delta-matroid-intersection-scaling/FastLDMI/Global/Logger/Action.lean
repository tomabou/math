import FastLDMI.Global.Join.Solve
import FastLDMI.TS2.Recursive.History
import FastLDMI.Canopy.Gauge

/-! # All physical commands retain the initial matrix -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a b c d : ℝ} {G : MM.Kernels}

open Action Pulse Numeric.Machine Engine
variable {t : ℕ} {I : Type} [Fintype I] [DecidableEq I] {cpu : Machine t m I K}
    {x y : Global.Frame t m I K} {s : State t m I K}
    {r r' : Runtime (Fin t) I K (Fin m)} {q : Request (Fin t) (Fin m)}
    {B : HeapTree t m} {P : Mask m} {cost : Clock} {zone : Zone}


def Holds (r : Runtime (Fin t) I K (Fin m)) (a : Action (Runtime (Fin t) I K (Fin m))) :=
  ∀ {r' k}, a r' k → r'.seed = r.seed

theorem chain_holds {A : Type} {g : Action A} {w : A → Action (Runtime (Fin t) I K (Fin m))}
    (c : ∀ a, Holds r (w a)) : Holds r (chain g w) := by
  rintro _ _ ⟨i,_,_,_,e,_⟩; exact c i e

theorem branch_holds {b : Bool} {g w : Action (Runtime (Fin t) I K (Fin m))}
    (c : Holds r g) (d : Holds r w) : Holds r (Action.branch b g w) := by
  rintro _ _ ⟨_,e,_⟩;split at e
  · exact c e
  exact d e

theorem decode_holds {A : Type} {w : A → Action (Runtime (Fin t) I K (Fin m))} {o : Option A}
    (c : ∀ a, Holds r (w a)) : Holds r (decode o w) := by
  rintro _ _ ⟨_,e,_⟩;cases o with
  | none => exact (show False from e).elim
  | some a => exact c a e

theorem calc_holds {w : Pulse (Runtime (Fin t) I K (Fin m))}
    (e : w.val.seed = r.seed) : Holds r (calcOn w) := by
  rintro _ _ ⟨rfl,_⟩; exact e

set_option maxHeartbeats 900000 in
theorem command_holds (q : Request (Fin t) (Fin m)) : Holds r (command cpu B r q) := by
  cases q <;> simp only [command,resetAction,rebuild,storeBand] <;>
    repeat' first
      | (apply chain_holds; intro x)
      | (apply branch_holds)
      | (apply decode_holds; intro x)
      | (apply calc_holds; rfl)

theorem preserves {c : ℕ} (a : (engine cpu).call x q s c) : s.raw.seed = x.raw.raw.seed := by
  obtain ⟨⟨_,_,_,p,g,_⟩,_⟩ := a
  exact (command_holds _ g).trans (calc_holds (r := x.raw.raw) rfl p)

end
end FastLDMI.Global.Logger
