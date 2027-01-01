import FastLDMI.Execution.Console.Raise
import FastLDMI.Execution.Console.Reset
import FastLDMI.Execution.Console.Band
import FastLDMI.Execution.Console.Panel
import FastLDMI.Execution.Console.Release

/-! # One routine per request tag

The request fields have already been loaded by the caller at the
command boundary. They are carried as operands, never as code. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "R" => Request T W

inductive Kind where
  | reset | watch | batch | maximum | consume | prepare | release | sizes | width | raise | align
  deriving DecidableEq

def Payload (m i : ℕ) : Kind → Type
  | .consume => Bool
  | .prepare => ℕ
  | .width => Finset (Fin m) × Bool × (Fin m → Option ℕ)
  | .raise => Finset (Fin m) × Bool × (Fin m → ℕ) × (Tips m i → ℤ)
  | .align => Numeric.Tree (Tips m i) (Fin m)
  | _ => Unit

def unpack : Request T W → Σ u, Payload m i u
  | .reset => ⟨.reset,()⟩
  | .watch => ⟨.watch,()⟩
  | .batch => ⟨.batch,()⟩
  | .maximum => ⟨.maximum,()⟩
  | .consume a => ⟨.consume,a⟩
  | .prepare a => ⟨.prepare,a⟩
  | .release => ⟨.release,()⟩
  | .sizes => ⟨.sizes,()⟩
  | .width s j f => ⟨.width,s,j,f⟩
  | .raise s j f d => ⟨.raise,s,j,f,d⟩
  | .align t => ⟨.align,t⟩

abbrev PacketIn (m i : ℕ) (K : Type) (k : Kind) :=
  (HeapTree (Entry.Code.width m i) m × Raw.Page m i K) × Payload m i k

def tree : Arg m i K (((H × Pg) × A) × Pg) H := .old (.left (.left .input))

def data : Arg m i K ((Γ × A) × B) A := .old .last

/-- Only the request tag selects the routine. -/
def after : (k : Kind) → Routine m i K (PacketIn m i K k × Pg) Pg
  | .reset => reset .last
  | .watch => watch .last
  | .batch => batch .last
  | .maximum => maximum .last
  | .consume => consume .last data
  | .prepare => prepare .last data
  | .release => release .last
  | .sizes => sizes .last tree
  | .width => width .last tree (.left data) (.left (.right data)) (.right (.right data))
  | .raise => raise .last tree (.left data) (.left (.right data))
      (.left (.right (.right data))) (.right (.right (.right data)))
  | .align => align .last

def body (k : Kind) : Routine m i K (PacketIn m i K k) Pg :=
  .bind (put (.right (.left .input))) (after k)

def issue (b : Book p) (t : H) (r : Pg) (a : Request T W) (z : Pg) (q : ProgramList b) :=
  let d := unpack a
  (body d.1).Run b ((t,r),d.2) z q

end
end FastLDMI.Console
