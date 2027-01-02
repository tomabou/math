import NR15.Root.DisplayCut
import NR15.Root.HallSecondPack
import NR15.Root.SeatRoster

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

def retag (r g : ℕ → ℕ) (a i : ℕ) := if i < a then r i else g i

theorem retag_old (u : i < a) : retag r g a i = r i := ite_eq_left u

theorem retag_new (u : a ≤ i) : retag r g a i = g i := ite_eq_right (not_lt.mpr u)

def wall (t a n i : ℕ) := t + (a+n-i)

theorem wall_low (d : i ∈ Ico a (a+n)) : t < wall t a n i ∧ wall t a n i ≤ t+n := by
  obtain ⟨_,_⟩ := mem_Ico.mp d
  unfold wall; omega

theorem wall_strict (p : i < j) (d : j ∈ Ico a (a+n)) : wall t a n j < wall t a n i := by
  obtain ⟨_,_⟩ := mem_Ico.mp d
  unfold wall; omega

def yAt (a : ℕ) (s : Stack) (i : ℕ) := s.2 (slotIndex a s.1 i)

def pinPlace (a t b : ℕ) (s : Stack) (x : ℕ) (paint : Mem Bool) (i : ℕ) : Gate.Place :=
  Gate.place (x,paint x) (yAt a s i,paint (yAt a s i)) a (wall t a s.1 i) b

def pinCard (F : Type) [Field F] (a : ℕ) (s : Stack) (x i : ℕ) : Card F :=
  card 2 a i Stack.zero (leafStore F (yAt a s i) x)

abbrev Second (F : Type) := (Gate.Board × Cards F) × (ℕ × ℕ) × Stack × ℕ × Mem Bool

def second (u : Second F) :=
  push u.1.1 u.1.2 u.2.2.1.1
    (pinPlace (Gate.extent u.1.1) u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
    (pinCard F (Gate.extent u.1.1) u.2.2.1 u.2.2.2.1)

theorem quick_second : Quick F (fun u : Second F => u.2.2.1.1) second :=
  quick_push (B:=fun u : Second F => u.1.1) (Y:=fun u => u.1.2) (by circuit) (by circuit)
    (by circuit)
    (a:=fun u => pinPlace (Gate.extent u.1.1) u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
    (y:=fun u => pinCard F (Gate.extent u.1.1) u.2.2.1 u.2.2.2.1)
    (by circuit) (by circuit)

end NR15.Root.Display
