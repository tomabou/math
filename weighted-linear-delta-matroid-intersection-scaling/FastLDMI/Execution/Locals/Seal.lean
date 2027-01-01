import FastLDMI.Execution.Locals.Source

/-! # Fixed-size records, empty tags and disjoint-union labels -/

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

inductive Seal (m i : ℕ) (K Γ : Type) : Type → Type 1 where
  | mark : Source m i K Γ (ℤ) → Seal m i K Γ (Scaling.Mark)
  | left : Source m i K Γ ((Tips m i)) → Seal m i K Γ ((Axes (Tips m i) (Fin i)))
  | initial : Source m i K Γ (Finset (Fin i)) →
      Source m i K Γ (Finset (Fin i)) → Seal m i K Γ (Tier.Record (Fin i))
  | empty : Seal m i K Γ (Tier.Bin (Axes (Tips m i) (Fin i)) K)
  | fresh : Source m i K Γ (Tier.Record (Fin i)) →
      Source m i K Γ ((Arbor.Store (Axes (Tips m i) (Fin i)) K)) → Seal m i K Γ ((Install.Snapshot (Tips m i) (Fin i) K))
  | snapshot : Source m i K Γ (Tier.Record (Fin i)) → Source m i K Γ (Tier.Bin (Axes (Tips m i) (Fin i)) K) →
      Source m i K Γ ((Arbor.Store (Axes (Tips m i) (Fin i)) K)) → Seal m i K Γ ((Install.Snapshot (Tips m i) (Fin i) K))
  | memory : Source m i K Γ (Finset (Tips m i)) → Source m i K Γ ((Tips m i) → ℤ) →
      Source m i K Γ ((Fin i) → Scaling.Mark) →
      Source m i K Γ ((Install.Snapshot (Tips m i) (Fin i) K)) → Seal m i K Γ ((Archive m i K))
  | scene : Source m i K Γ (Numeric.Tree (Tips m i) (Fin m)) →
      Source m i K Γ (SiteGrid (Tips m i) (Fin i) (Fin m)) → Source m i K Γ ((Archive m i K)) →
      Source m i K Γ ((Fin i) → ℤ) →
      Source m i K Γ (Finset (Fin m)) → Seal m i K Γ ((Scene (Tips m i) (Fin i) K (Fin m)))
  | page : Source m i K Γ (Mat (Axes (Tips m i) (Fin i)) K) → Source m i K Γ ((Fin i) → ℤ) →
      Source m i K Γ (SiteGrid (Tips m i) (Fin i) (Fin m)) → Source m i K Γ ((Archive m i K)) →
      Source m i K Γ (Option Zone) → Source m i K Γ (Option (Extra (Tips m i) (Fin i) K)) →
      Source m i K Γ (Option ((Fin m) → ℕ)) → Seal m i K Γ ((Raw.Page m i K))

def Seal.run (p : Bank m i K) : {A : Type} → Seal m i K Γ A → Γ → Script p A
  | _,.mark a0, x => Script.build (Scaling.Mark.mk (a0.val p x) none)
  | _,.left a0, x => Script.build (Sum.inl (a0.val p x))
  | _,.initial a0 a1, x => Script.build (Tier.Record.mk (a0.val p x) (a1.val p x) 0)
  | _,.empty, _ => Script.build .empty
  | _,.fresh a0 a1, x => Script.build (Install.Snapshot.mk (a0.val p x) .empty (a1.val p x))
  | _,.snapshot a0 a1 a2, x => Script.build (Install.Snapshot.mk (a0.val p x) (a1.val p x) (a2.val p x))
  | _,.memory a0 a1 a2 a3, x => Script.build (Memory.mk (a0.val p x) (a1.val p x) (a2.val p x) (a3.val p x))
  | _,.scene a0 a1 a2 a3 a4, x =>
      Script.build (Scene.mk (a0.val p x) (a1.val p x) (a2.val p x) (a3.val p x)
        (a4.val p x))
  | _,.page a0 a1 a2 a3 a4 a5 a6, x =>
      Script.build (Runtime.mk (a0.val p x) (a1.val p x) (a2.val p x) (a3.val p x)
        (a4.val p x) (a5.val p x) (a6.val p x))

end
end FastLDMI.Locals
