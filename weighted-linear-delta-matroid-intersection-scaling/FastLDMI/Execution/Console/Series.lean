import FastLDMI.Execution.Console.Interface

/-! # Running each activity once and in order -/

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

open Wires (Aligned)

inductive Series (b : Book p) (h : 0 < m) : List (Activity m i K) → ProgramList b → Prop
  | nil : Series b h [] []
  | cons {a l q r} (first : Activity.Run b h a q) (next : Series b h l r) :
      Series b h (a::l) (q ++ r)

variable {h : 0 < m} {a : List (Activity m i K)} {q r : ProgramList b}
    {w : List Piece} {f : List Fragment}

theorem Series.single (d : Series b h a q) (e : Series b h a r) : q = r := by
  induction d generalizing r with
  | nil => cases e; rfl
  | cons u _ ih =>
    cases e with
    | cons v t => rw [Activity.single u v,ih t]

def Pairing (b : Book p) (h : 0 < m) :=
  List.Forall₂ (fun (g : Fragment) (a : Activity m i K) => Covers b g (a.Run b h))

theorem send (c : Pairing b h f a) (e : Sequence f w) :
    ∃ q, Series b h a q ∧ Aligned b w q := by
  unfold Pairing at c
  induction c generalizing w with
  | nil =>
    cases e
    exact ⟨[],.nil,marks b []⟩
  | cons d _ ih =>
    cases e with
    | cons u v =>
      obtain ⟨l,g,p⟩ := d.forward u
      obtain ⟨r,j,k⟩ := ih v
      exact ⟨_,.cons g j,cat p k⟩

theorem receive (c : Pairing b h f a) (e : Series b h a q) :
    ∃ w, Sequence f w ∧ Aligned b w q := by
  unfold Pairing at c
  induction c generalizing q with
  | nil =>
    cases e
    exact ⟨[],.nil,marks b []⟩
  | cons d _ ih =>
    cases e with
    | cons u v =>
      obtain ⟨l,g,p⟩ := d.backward u
      obtain ⟨r,j,k⟩ := ih v
      exact ⟨_,.cons g j,cat p k⟩

end
end FastLDMI.Console
