import FastLDMI.Execution.Locals.Source

/-! # The scalar and data movement instructions

Table indices are restricted to the tips, public entries and their
stored disjoint union. Membership reads a bit at one concrete address.
The only literals here are Booleans and the integer zero. -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

inductive Read (m i : ℕ) (K Γ : Type) : Type → Type 1 where
  | collect {A : Type} : Source m i K Γ (A) → Read m i K Γ (A)
  | left {A B : Type} : Source m i K Γ (A × B) → Read m i K Γ (A)
  | right {A B : Type} : Source m i K Γ (A × B) → Read m i K Γ (B)
  | present {A : Type} : Source m i K Γ (A) → Read m i K Γ (Option A)
  | pair {A B : Type} : Source m i K Γ (A) → Source m i K Γ (B) → Read m i K Γ (A × B)
  | tip : Source m i K Γ ((Tips m i) → ℤ) → Source m i K Γ ((Tips m i)) → Read m i K Γ (ℤ)
  | digit : Source m i K Γ ((Fin i) → ℤ) → Source m i K Γ ((Fin i)) → Read m i K Γ (ℤ)
  | entry : Source m i K Γ ((Axes (Tips m i) (Fin i)) → ℤ) →
      Source m i K Γ ((Axes (Tips m i) (Fin i))) → Read m i K Γ (ℤ)
  | mark : Source m i K Γ ((Fin i) → Scaling.Mark) → Source m i K Γ ((Fin i)) → Read m i K Γ (Scaling.Mark)
  | maskTip : Source m i K Γ (Finset (Tips m i)) → Source m i K Γ ((Tips m i)) → Read m i K Γ (Bool)
  | maskDigit : Source m i K Γ (Finset (Fin i)) → Source m i K Γ ((Fin i)) → Read m i K Γ (Bool)
  | plus : Source m i K Γ (ℤ) → Source m i K Γ (ℤ) → Read m i K Γ (ℤ)
  | minus : Source m i K Γ (ℤ) → Source m i K Γ (ℤ) → Read m i K Γ (ℤ)
  | negative : Source m i K Γ (ℤ) → Read m i K Γ (ℤ)
  | half : Source m i K Γ (ℤ) → Read m i K Γ (ℤ)
  | zero : Read m i K Γ (ℤ)
  | flag (v : Bool) : Read m i K Γ (Bool)

def Read.run (p : Bank m i K) : {A : Type} → Read m i K Γ A → Γ → Script p A
  | _,.collect a0, x => Script.slot (a0.val p x)
  | _,.left a0, x => Script.left (a0.val p x)
  | _,.right a0, x => Script.right (a0.val p x)
  | _,.present a0, x => Script.present (a0.val p x)
  | _,.pair a0 a1, x => Script.pair (a0.val p x) (a1.val p x)
  | _,.tip a0 a1, x => Script.get (a0.val p x) (a1.val p x)
  | _,.digit a0 a1, x => Script.get (a0.val p x) (a1.val p x)
  | _,.entry a0 a1, x => Script.get (a0.val p x) (a1.val p x)
  | _,.mark a0 a1, x => Script.get (a0.val p x) (a1.val p x)
  | _,.maskTip a0 a1, x => Script.bit (a0.val p x) (a1.val p x)
  | _,.maskDigit a0 a1, x => Script.bit (a0.val p x) (a1.val p x)
  | _,.plus a0 a1, x => Script.add (a0.val p x) (a1.val p x)
  | _,.minus a0 a1, x => Script.sub (a0.val p x) (a1.val p x)
  | _,.negative a0, x => Script.neg (a0.val p x)
  | _,.half a0, x => Script.half (a0.val p x)
  | _,.zero, _ => Script.zero
  | _,.flag v, _ => Script.truth v

end
end FastLDMI.Locals
