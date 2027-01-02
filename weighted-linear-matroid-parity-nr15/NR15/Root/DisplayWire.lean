import NR15.Root.TurnRefill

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

inductive Input (ι : I → ℕ) (χ : I → Bool) (z : Notes F) :
    Finset I → (I → F) → ℕ → Bool → Prop where
  | unit {x : I} {S : Finset I} (d : x ∈ S) :
      Input ι χ z S (axis F x) (ι x) (χ x)
  | compiled {S : Finset I} {L : Flag.Sequence I F} {A : Wires.Result F}
      {j a : ℕ} (d : Feeds ι χ S L A) (u : Held z.1.2 z.1.1 a A) (t : j < L.length) :
      Input ι χ z S L[j].1 (addr a (Wires.len A) j) (Wires.palette A j)

variable {α : Bool}
variable (u₀ : Input ι χ z S f k α)
include u₀

theorem Input.on : On S f := by
  cases u₀ with
  | unit d => exact on_axis d
  | compiled d _ t => exact d.on _ t

theorem Input.tone : Wires.Mono χ α f := by
  cases u₀ with
  | @unit i _ d =>
    intro j u
    by_cases h : j = i
    · rw [h]
    simp [axis,h] at u
  | compiled d _ t => exact d.color _ t

theorem Input.keep (a : ∀ i A, Held z.1.2 z.1.1 i A → Held z'.1.2 z'.1.1 i A) :
    Input ι χ z' S f k α := by
  cases u₀ with
  | unit d => exact .unit d
  | compiled d p t => exact .compiled d (a _ _ p) t

theorem Input.scope (v : Vault.Scope ι S m)
    (h : ∀ a A, Held z.1.2 z.1.1 a A → a + Wires.len A ≤ m+n) :
    k < m+n := by
  cases u₀ with
  | unit d => exact (v _ d).trans_le (Nat.le_add_right _ _)
  | compiled d p t => exact (addr_hi (t.trans_eq d.size.symm)).trans_le (h _ _ p)

theorem Input.separate (v : Vault.Scope ι S m) (p : m ≤ j)
    (w : Spare z.1.2 z.1.1 j) : k ≠ j := by
  cases u₀ with
  | unit d => exact ((v _ d).trans_le p).ne
  | compiled d u t =>
    obtain b|b := w _ _ u
    · exact (b.trans_le addr_lo).ne'
    exact ((addr_hi (t.trans_eq d.size.symm)).trans_le b).ne

end NR15.Root.Display
