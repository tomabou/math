import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.Arms.TJ.Cull.Tables

set_option linter.unusedSectionVars false
set_option maxRecDepth 2800
set_option maxHeartbeats 500000

namespace FastLDMI.Audit.StrictScalars.Cull
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K] {z : K → Bool}

open Gliding.Columns (divide divide_eq)
open Finset

/-! Compute one mask bit and one scalar per table entry.
A, J, U are input masks. The implementation never forms a filtered set. -/

inductive Op (I : Type) where
  | maskA (i : I) | maskJ (i : I) | maskU (i : I) | classAt (i : I)
  | read | write | indexEq | andBit | selectBit | selectField | one | ret
  | symbol (i : I) | tag | branch | readRow | entry (i : I) | readF

def active (A J : Finset I) (ψ : I → I) (i : I) : Bool :=
  if i ∈ A then decide (ψ i = i) else decide (i ∈ J)

theorem active_iff (A J : Finset I) (ψ : I → I) (i : I) :
    active A J ψ i = true ↔ i ∈ live A J ψ := by
  by_cases e : i ∈ A <;> simp [active,live,roots,e]

def idle (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I) : Measured (Bool × K) :=
  let ops : List (Op I) := [.read,.read,.maskA i,.read,.classAt i,.indexEq,.read,.maskJ i,
    .selectBit,.read,.maskU i,.andBit,.one,.write,.write,.ret]
  ⟨(active A J ψ i && decide (i ∈ U),1),ops.length⟩

theorem idle_eq (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I) :
    idle (K:=K) A J ψ U i = Pay.idle A J ψ U i := by
  have e : (active A J ψ i && decide (i ∈ U)) = decide (i ∈ live A J ψ ∩ U) :=
    Bool.eq_iff_iff.mpr (by simp [active_iff])
  simp only [idle,Pay.idle,e]
  rfl

def component (M : I → Symbol I K) : Option I → I → Measured K
  | none,i => ⟨(M i).f,([.symbol i,.read,.readF] : List (Op I)).length⟩
  | some j,i => ⟨(M i).r j,([.symbol i,.readRow,.entry j] : List (Op I)).length⟩

theorem component_eq (M : I → Symbol I K) (p : Option I) (i : I) :
    component M p i = ⟨coord M p i,3⟩ := by
  cases p <;> rfl

def advance (z : K → Bool) (M : I → Symbol I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (k : I) (p : Option I) (b : Bool) (i : I) :
    Measured (Bool × K) :=
  let mask : List (Op I) := [.read,.maskA i,.classAt i,.indexEq,.maskJ i,.selectBit,
    .read,.maskU i,.indexEq,.read,.selectBit,.andBit]
  let keep := active A J ψ i && (if i = k then b else decide (i ∈ U))
  let pick : List (Op I) := [.tag,.branch,.indexEq,.one,.selectField,.write,.write,.ret]
  let x := component M p i
  let d := component M p k
  let q := divide z x.result d.result
  ⟨(keep,if ψ i = k then q.value else 1),mask.length + x.time + d.time + q.cost + pick.length⟩

theorem advance_eq (h : ZeroOracle z) (M : I → Symbol I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (k : I) (p : Option I) (b : Bool) (i : I) :
    advance z M A J ψ U k p b i = Pay.advance M A J ψ U k p b i := by
  have e : (active A J ψ i && (if i = k then b else decide (i ∈ U))) =
      decide (i ∈ Pattern.remain (live A J ψ) U k b) :=
    Bool.eq_iff_iff.mpr (by by_cases f : i = k <;> simp [active_iff,Pattern.remain,f])
  simp only [advance,Pay.advance,component_eq,divide_eq h,e,byRoot]
  rfl

theorem tables_eq (h : ZeroOracle z) (o : Order I) (M : I → Symbol I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (k : I) (p : Option I) (b : Bool) (l : List (Label I K)) :
    Pay.table o (idle A J ψ U) l = Pay.table o (Pay.idle A J ψ U) l ∧
    Pay.table o (advance z M A J ψ U k p b) l = Pay.table o (Pay.advance M A J ψ U k p b) l := by
  rw [funext (idle_eq (K:=K) A J ψ U),funext (advance_eq h M A J ψ U k p b)]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Audit.StrictScalars.Cull
