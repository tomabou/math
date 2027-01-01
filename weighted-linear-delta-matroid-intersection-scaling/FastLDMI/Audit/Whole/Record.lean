import FastLDMI.Audit.Whole.Public

/-! # The full journal from setup through witness decoding -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


/-- Setup has the original costed interpreter's value and clock. The tape
starts with the move into the reduction. Each subsequent entry is an
actual operation or an actual digit call. -/
structure Journal (P : Program) (test : ZeroOracle z) (n x y : ℕ) where
  setup : Numeric.Dispatch.Value Numeric.Dynamic.Margin.Settings
  tape : P.Trace test n x y

variable {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}

def Journal.total (r : P.Journal test n x y) :=
  r.setup.ticks + Whole.ticks r.tape

def journal (l : P.Trace test n x y) : P.Journal test n x y :=
  ⟨prepareDims P.degree n x y, .reduction .move :: l⟩

theorem journal_total (l : P.Trace test n x y) :
    (journal l).total = (prepareDims P.degree n x y).ticks + 1 + Whole.ticks l :=
  (Nat.add_assoc _ 1 _).symm

/-- The controller in `P.pages` is instantiated by the output of the
same `prepareDims` as in `journal`. -/
def recorded (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : P.Journal test n x y) : Prop :=
  ∃ l, P.body test J s l ∧ r = journal l

theorem physical_iff_recorded (P : Program) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ r, P.recorded test J s r ∧ t = r.total := by
  rw [physical_iff_body P test h]
  constructor
  · rintro ⟨l,a,b⟩
    exact ⟨_,⟨l,a,rfl⟩,b.trans (journal_total l).symm⟩
  · rintro ⟨_,⟨l,a,rfl⟩,t⟩
    exact ⟨l,a,t.trans (journal_total l)⟩

theorem recorded_single (d : P.Fixed)
    {s t : LDMI.Result n x y} {a b : P.Journal test n x y}
    (r : P.recorded test J s a) (w : P.recorded test J t b) :
    s = t ∧ a = b := by
  obtain ⟨_,u,rfl⟩ := r
  obtain ⟨_,v,rfl⟩ := w
  obtain ⟨rfl,rfl⟩ := body_single d u v
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Global.Program
