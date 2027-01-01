import FastLDMI.Audit.CallTree.Selected
import FastLDMI.Audit.CallTree.Fragments
import FastLDMI.Audit.CallTree.Run

/-! # Action-level journals and duration without a time side condition -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


/-- This log contains both the ordered call tree and the inner pieces
of every physical action along it. -/
structure Transcript (P : Program) (test : ZeroOracle z) (n x y : ℕ) where
  calls : P.Calls test n x y
  events : List CallTree.Piece

variable {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}

def parts (f : P.Calls test n x y) :=
  letI := test.equality
  CallTree.Handler.pieces (P.installs K n x y) f

def executes (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : P.Transcript test n x y) : Prop :=
  P.routed test J s r.calls ∧ CallTree.Sequence (parts r.calls) r.events

def Transcript.clock (r : P.Transcript test n x y) : ℕ :=
  (prepareDims P.degree n x y).ticks + 1 + CallTree.duration r.events

theorem Transcript.clocks {s : LDMI.Result n x y} {r : P.Transcript test n x y}
    (d : P.Stable) (a : P.executes test J s r) :
    r.clock = elapsed r.calls := by
  letI := test.equality
  have e := CallTree.Handler.counts (d.safe (K:=K)) r.calls a.2
  rw [Transcript.clock,elapsed,e,CallTree.total_eq]

theorem Transcript.journal_clock {s : LDMI.Result n x y} {r : P.Transcript test n x y}
    (d : P.Stable) (a : P.executes test J s r) :
    r.clock = (journal (P:=P) (test:=test) (CallTree.forget r.calls)).total :=
  (Transcript.clocks d a).trans (elapsed_journal r.calls)

theorem physical_iff_executes (d : P.Stable) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ r, P.executes test J s r ∧ t = r.clock := by
  letI := test.equality
  rw [physical_iff_routed P test h]
  constructor
  · rintro ⟨f,a,b⟩
    obtain ⟨l,g,e⟩ := CallTree.Handler.plays (P.installs K n x y) f
    exact ⟨⟨f,l⟩,⟨a,g⟩,by rw [Transcript.clock];dsimp only;rw [e];exact b⟩
  · rintro ⟨r,a,b⟩
    exact ⟨r.calls,a.1,b.trans (Transcript.clocks d a)⟩

theorem executes_single (d : P.Stable) (u : P.Rigid) {s t : LDMI.Result n x y}
    {a b : P.Transcript test n x y}
    (p : P.executes test J s a) (q : P.executes test J t b) :
    s = t ∧ a = b := by
  letI := test.equality
  cases a with
  | mk f i =>
    cases b with
    | mk g j =>
      obtain ⟨rfl,h⟩ := routed_single u p.1 q.1
      change f = g at h
      subst g
      obtain rfl := CallTree.Handler.single (d.safe (K:=K)) f p.2 q.2
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Global.Program
