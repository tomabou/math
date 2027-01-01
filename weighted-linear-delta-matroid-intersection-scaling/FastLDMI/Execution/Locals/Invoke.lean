import FastLDMI.Execution.Locals.Source
import FastLDMI.Execution.Boundary.Clock

/-! # Seven named calls, each with its actual arguments

The search mode is in the code. The only terminal index used to
construct the grid is the first index of the tip domain. -/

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

inductive Invoke (m i : ℕ) (K Γ : Type) : Type → Type 1 where
  | mount : Source m i K Γ (Mat (Axes (Tips m i) (Fin i)) K × ((Axes (Tips m i) (Fin i)) → ℤ)) → Invoke m i K Γ ((Arbor.Store (Axes (Tips m i) (Fin i)) K))
  | grid (h : 0 < m) : Source m i K Γ (Entry.Seed m i K) → Invoke m i K Γ (SiteGrid (Tips m i) (Fin i) (Fin m))
  | pivot : Source m i K Γ (Mat (Axes (Tips m i) (Fin i)) K) →
      Source m i K Γ (Finset (Axes (Tips m i) (Fin i))) → Invoke m i K Γ (Bool × Mat (Axes (Tips m i) (Fin i)) K)
  | update : Source m i K Γ (Finset (Tips m i)) → Source m i K Γ ((Arbor.Store (Axes (Tips m i) (Fin i)) K)) →
      Source m i K Γ (Cargo (Tips m i) (Fin i) K) → Invoke m i K Γ (Cargo (Tips m i) (Fin i) K)
  | probe : Source m i K Γ (Finset (Tips m i)) →
      Source m i K Γ ((Arbor.Store (Axes (Tips m i) (Fin i)) K)) → Invoke m i K Γ (Bool)
  | search (mode : Boundary.Choice) : Source m i K Γ (Finset (Tips m i)) → Source m i K Γ ((Tips m i) → ℤ) →
      Source m i K Γ ((Fin i) → ℤ) →
      Source m i K Γ ((Install.Snapshot (Tips m i) (Fin i) K)) → Invoke m i K Γ (Finset (Tips m i) × (Install.Snapshot (Tips m i) (Fin i) K))
  | price : Source m i K Γ ((Fin i) → ℤ) → Source m i K Γ ((Archive m i K)) →
      Source m i K Γ ((Archive m i K)) → Invoke m i K Γ ((Archive m i K))

def Invoke.target (p : Bank m i K) : {A : Type} → Invoke m i K Γ A → Γ → Method m i K A
  | _,.mount a0, x => (.mount (Matrix.of (a0.val p x).1,(a0.val p x).2))
  | _,.grid h a0, x => (.grid (a0.val p x) (Global.terminal h i))
  | _,.pivot a0 a1, x => (.pivot (a0.val p x) (a1.val p x))
  | _,.update a0 a1 a2, x => (.update (a0.val p x) (a1.val p x) (a2.val p x))
  | _,.probe a0 a1, x => (.probe (a0.val p x) (a1.val p x))
  | _,.search mode a0 a1 a2 a3, x =>
      (.search mode (a0.val p x) (a1.val p x) (a2.val p x) (a3.val p x))
  | _,.price a0 a1 a2, x => (.price (a0.val p x) (a1.val p x) (a2.val p x))

variable [Field K] [DecidableEq K]

def Invoke.run (p : Bank m i K) (t : Invoke m i K Γ A) (x : Γ) : Script p A :=
  Script.invoke (t.target p x)

theorem Invoke.paid (p : Bank m i K) (t : Invoke m i K Γ A) (x : Γ) :
    let f := t.run p x
    let v := Boundary.run p (t.target p x)
    f.value = v.val ∧ f.tape = [.method (t.target p x)] ∧ elapsed p f.tape = v.time :=
  ⟨rfl,rfl,Nat.add_zero _⟩

end
end FastLDMI.Locals
