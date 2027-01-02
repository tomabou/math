import NR15.Root.DisplaySlice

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

open Ledger
abbrev Card (F : Type) := ((ℕ × ℕ) × ℕ) × Stack × Ink F
abbrev Cards (F : Type) := Mem (Card F)

def code : Role I F → ℕ
  | .source _ => 0
  | .first .. => 1
  | .second .. => 2

def kind (Y : Cards F) (i : ℕ) := (Y i).1.1.1
def key (Y : Cards F) (i : ℕ) := (Y i).1.1.2
def reprAt (Y : Cards F) (i : ℕ) := (Y i).1.2
def blockAt (Y : Cards F) (i : ℕ) := (Y i).2.1
def inkAt (Y : Cards F) (i : ℕ) := (Y i).2.2

def card (κ k r : ℕ) (s : Stack) (q : Ink F) : Card F := (((κ,k),r),s,q)

structure Labels (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (e : ℕ → Role I F)
    (R : Finset ℕ) (r : ℕ → ℕ) (B : Gate.Board) (Y : Cards F) : Prop where
  tag : ∀ i ∈ R, kind Y i = code (e i)
  link : ∀ i ∈ R, reprAt Y i = r i
  echo : ∀ i ∈ R, r i ≠ i → kind Y (r i) = 3 ∧ key Y (r i) = key Y i
  group : ∀ i ∈ R, ∀ j ∈ R, key Y i = key Y j ↔ (e i).area = (e j).area
  ink : ∀ i ∈ R, Patch ι (Hall.chosen e i) (weight e i) (inkAt Y i) (m-1)
  first : ∀ i ∈ R, (e i).tier = true → Vault.Pointed ι (e i).area (blockAt Y i)
  second : ∀ i ∈ R, ∀ S l k, e i = .second S l k →
    Gate.incoming B i = ι l ∧ Gate.ink B i = χ l
  tone : ∀ i ∈ R, (e i).tier = true → ∃ c, Wires.Mono χ c (weight e i)

variable {Y Y' : Cards F}
  (u₀ : Labels ι χ m e R r B Y)
include u₀

theorem Labels.restrict (s : H ⊆ R) : Labels ι χ m e H r B Y :=
  ⟨fun _ t => u₀.tag _ (s t),fun _ t => u₀.link _ (s t),fun _ t => u₀.echo _ (s t),
    fun _ p _ q => u₀.group _ (s p) _ (s q),fun _ t => u₀.ink _ (s t),
    fun _ t => u₀.first _ (s t),fun _ t => u₀.second _ (s t),fun _ t => u₀.tone _ (s t)⟩

theorem Labels.trims (b : i ∈ R) : kind Y i < 3 := by
  rw [u₀.tag i b]
  cases (e i) <;> simp [code]

theorem Labels.flag (b : i ∈ R) : kind Y i = 1 ↔ (e i).tier = true := by
  rw [u₀.tag i b]
  cases (e i) <;> simp [code,Role.tier]

end NR15.Root.Display
