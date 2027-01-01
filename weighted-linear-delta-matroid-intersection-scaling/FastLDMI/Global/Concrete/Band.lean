import FastLDMI.Global.Concrete.Account

/-! # Erasure of the semantic band set -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Concrete
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 2500

variable {V W K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    [DecidableEq W]

/-- The actual list of pairs is built by `SizePlan.tags`. Numerical
addresses and all control flow are unchanged by this erasure. -/
def direct (q : Device V W) : Device V W :=
  {q with c := {q.c with bands := ∅}}

variable (q : Device V W) (s : Slate.Solver K)

theorem piece_eq (a : Bool) (m : V → V) (k : Mask V) :
    Lineup.piece a (direct q) s m k = Lineup.piece a q s m k := by
  funext X x
  simp only [Lineup.piece,Lineup.act,Passage.create,Passage.retire,direct]

theorem visit_eq (a : Bool) (m : V → V) (k : Mask V) (l : List (Script V W K)) :
    Lineup.visit a (direct q) s m k l = Lineup.visit a q s m k l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    funext x
    simp only [Lineup.visit,piece_eq,ih]

theorem run_eq (a : Bool) (m : V → V) (k : Mask V) (S : Script V W K)
    (x : Cot.Physical V W K) :
    Lineup.run a (direct q) s m k S x = Lineup.run a q s m k S x := by
  unfold Lineup.run
  simp only [visit_eq q s]

theorem start_eq (T : Store V K) (m : V → V) (B : Matrix V V K) :
    Cache.start (direct q) s T m B = Cache.start q s T m B := by
  unfold Cache.start
  simp only [run_eq q s]
  rfl

theorem revise_eq (T : Store V K) (m m' : V → V) (D : Finset V)
    (f : Cache.Shift V W K) (x : Cache.Memory V W K) :
    Cache.revise (direct q) s T m m' D f x = Cache.revise q s T m m' D f x := by
  unfold Cache.revise
  simp only [run_eq q s]
  rfl

theorem replace_eq (m : MM.Kernels) (D : Finset V) :
    Cache.replace (K:=K) (direct q) m D = Cache.replace q m D := rfl

omit [Field K] [DecidableEq K] [DecidableEq W] in
theorem readout_eq (h : V) (T : Store V K) (x : Cache.Memory V W K) :
    Cache.readout (direct q) h T x = Cache.readout q h T x := rfl

variable {n : ℕ}

def bare (r : Cache.Rig V W K n) := {r with β := 0, bands := ∅}

omit [DecidableEq V] [Field K] [DecidableEq K] [DecidableEq W] in
theorem bare_eq (r : Cache.Rig V W K n) (d t) :
    (bare r).machine d t = direct (r.machine d t) := rfl

end
end FastLDMI.Global.Concrete
