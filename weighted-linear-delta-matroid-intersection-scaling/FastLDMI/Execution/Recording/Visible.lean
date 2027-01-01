import FastLDMI.Execution.Recording.Alphabet
import FastLDMI.Execution.Stored.Bound

/-! # A lossless scalar record and its local charging rule -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Recording
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 4300
set_option maxHeartbeats 410000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}
variable {d e : Saved.Script n x y K} {w z' : List (Datum K)} {l₁ l₂ : List ℕ}

/-- A mathematical observation of the actual instruction data. -/
def visible (d : Saved.Script n x y K) : List (Datum K) := d.map (record K)

theorem visible_injective (h : visible d = visible e) : d = e :=
  (List.map_injective_iff.mpr (show Function.Injective
    (record (A:=Saved.EntryType n x y K) K) from fun _ _ => faithful)) h

@[simp] theorem visible_length (d : Saved.Script n x y K) : (visible d).length = d.length :=
  by rw [visible,List.length_map]

def Records (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (w : List (Datum K)) :=
  ∃ d : Saved.Script n x y K, Saved.Runs a test J s d ∧ visible d = w

/-- A single instruction determines the fee through its compiled handler.
Ill-formed observations have no charge rule. -/
def Fee (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) (v : Datum K) (k : ℕ) :=
  ∃ u : Saved.EntryType n x y K, record K u = v ∧ Saved.price a test n x y u = k

def Bill (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Datum K)) (l : List ℕ) :=
  List.Forall₂ (Fee a test n x y) w l

theorem unique_fee {v : Datum K} {k m : ℕ}
    (p : Fee a test n x y v k) (q : Fee a test n x y v m) : k = m := by
  obtain ⟨u,r,h⟩ := p
  obtain ⟨w,s,j⟩ := q
  have l : u = w := lossless.mp (r.trans s.symm)
  exact h.symm.trans ((congrArg (Saved.price a test n x y) l).trans j)

end
end FastLDMI.Recording
