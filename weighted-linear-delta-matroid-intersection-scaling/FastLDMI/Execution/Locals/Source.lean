import FastLDMI.Execution.Locals.Fields

/-! # Names of existing inputs and scalar parameters

The context is a nested product of the original input and previously
computed results. A source only selects a component, a field, one of
the three immutable parameters, or one of two fixed tags. Each actual
instruction specifies how its sources are read. -/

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

inductive Source (m i : ℕ) (K : Type) : Type → Type → Type 1 where
  | arg {Γ : Type} : Source m i K Γ Γ
  | old {Γ A B : Type} : Source m i K Γ A → Source m i K (Γ × B) A
  | last {Γ B : Type} : Source m i K (Γ × B) B
  | fst {Γ A B : Type} : Source m i K Γ (A × B) → Source m i K Γ A
  | snd {Γ A B : Type} : Source m i K Γ (A × B) → Source m i K Γ B
  | field {Γ A B : Type} : Lens m i K A B → Source m i K Γ A → Source m i K Γ B
  | absent {Γ A : Type} : Source m i K Γ (Option A)
  | off {Γ : Type} : Source m i K Γ Bool
  | dim {Γ : Type} : Source m i K Γ ℕ
  | boundM {Γ : Type} : Source m i K Γ ℕ
  | cut {Γ : Type} : Source m i K Γ ℕ

def Source.val (p : Bank m i K) : {Γ A : Type} → Source m i K Γ A → Γ → A
  | _,_,.arg, x => x
  | _,_,.old a, x => a.val p x.1
  | _,_,.last, x => x.2
  | _,_,.fst a, x => (a.val p x).1
  | _,_,.snd a, x => (a.val p x).2
  | _,_,.field f a, x => f.get (a.val p x)
  | _,_,.absent, _ => none
  | _,_,.off, _ => false
  | _,_,.dim, _ => p.n
  | _,_,.boundM, _ => p.data.M
  | _,_,.cut, _ => p.cut

end
end FastLDMI.Locals
