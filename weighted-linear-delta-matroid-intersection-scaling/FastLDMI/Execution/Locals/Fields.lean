import FastLDMI.Execution.Boundary.Expand

/-! # Descriptor projections available to the local programs -/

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

/-- A projection can refer to a field of a fixed-size descriptor.
There is no case for an array access or a function application. -/
inductive Lens (m i : ℕ) (K : Type) : Type → Type → Type 1 where
  | seedMat : Lens m i K (Entry.Seed m i K) (Mat (Axes (Tips m i) (Fin i)) K)
  | seedPrices : Lens m i K (Entry.Seed m i K) ((Axes (Tips m i) (Fin i)) → ℤ)
  | scalar : Lens m i K (Scaling.Mark) (ℤ)
  | active : Lens m i K (Archive m i K) (Finset (Tips m i))
  | price : Lens m i K (Archive m i K) ((Tips m i) → ℤ)
  | marks : Lens m i K (Archive m i K) ((Fin i) → Scaling.Mark)
  | snap : Lens m i K (Archive m i K) ((Install.Snapshot (Tips m i) (Fin i) K))
  | saved : Lens m i K ((Install.Snapshot (Tips m i) (Fin i) K)) (Tier.Record (Fin i))
  | bank : Lens m i K ((Install.Snapshot (Tips m i) (Fin i) K)) (Tier.Bin (Axes (Tips m i) (Fin i)) K)
  | tree : Lens m i K ((Install.Snapshot (Tips m i) (Fin i) K)) ((Arbor.Store (Axes (Tips m i) (Fin i)) K))
  | chosen : Lens m i K (Tier.Record (Fin i)) (Finset (Fin i))
  | seed : Lens m i K (Raw.Page m i K) (Mat (Axes (Tips m i) (Fin i)) K)
  | digits : Lens m i K (Raw.Page m i K) ((Fin i) → ℤ)
  | grid : Lens m i K (Raw.Page m i K) (SiteGrid (Tips m i) (Fin i) (Fin m))
  | mem : Lens m i K (Raw.Page m i K) (Archive m i K)
  | phase : Lens m i K (Raw.Page m i K) (Option Zone)
  | extra : Lens m i K (Raw.Page m i K) (Option (Extra (Tips m i) (Fin i) K))
  | scratch : Lens m i K (Raw.Page m i K) (Option ((Fin m) → ℕ))

def Lens.get : {A B : Type} → Lens m i K A B → A → B
  | _,_,.seedMat, x => x.mat
  | _,_,.seedPrices, x => x.prices
  | _,_,.scalar, x => x.z
  | _,_,.active, x => x.active
  | _,_,.price, x => x.price
  | _,_,.marks, x => x.marks
  | _,_,.snap, x => x.snap
  | _,_,.saved, x => x.saved
  | _,_,.bank, x => x.bank
  | _,_,.tree, x => x.tree
  | _,_,.chosen, x => x.saved
  | _,_,.seed, x => x.seed
  | _,_,.digits, x => x.digits
  | _,_,.grid, x => x.grid
  | _,_,.mem, x => x.mem
  | _,_,.phase, x => x.phase
  | _,_,.extra, x => x.extra
  | _,_,.scratch, x => x.scratch

end
end FastLDMI.Locals
