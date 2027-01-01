import FastLDMI.Execution.Console.Arguments

/-! # Typed service addresses -/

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

/-- The service address contains only a name and, where required,
a weight table or the zone computed by this command. -/
inductive Gate (m i : ℕ) (K Γ : Type) : Type → Type → Type 1
  | harvest : Gate m i K Γ (Arbor.Store (Axes (Tips m i) (Fin i)) K) (Canopy (Fin m) (Fin i) K)
  | rebuild : Gate m i K Γ (Arbor.Store (Axes (Tips m i) (Fin i)) K × Mat (Axes (Tips m i) (Fin i)) K)
      (Square (Tips m i) (Fin i) K × Cargo (Tips m i) (Fin i) K)
  | watch : Arg m i K Γ (Fin i → ℤ) →
      Gate m i K Γ (Packet (Tips m i) (Fin i) K) (Packet (Tips m i) (Fin i) K)
  | batch : Arg m i K Γ (Fin i → ℤ) →
      Gate m i K Γ (Packet (Tips m i) (Fin i) K) (Packet (Tips m i) (Fin i) K)
  | prepare : Arg m i K Γ (Fin i → ℤ) →
      Gate m i K Γ (Archive m i K × ℕ) (Archive m i K)
  | sizes : Gate m i K Γ (Numeric.Tree (Tips m i) (Fin m) × SiteGrid (Tips m i) (Fin i) (Fin m) ×
        Finset (Tips m i)) (Fin m → ℕ)
  | individual : Gate m i K Γ (Global.Scene (Tips m i) (Fin i) K (Fin m) × (Fin m → Option ℕ))
      (Fin m → ℕ)
  | trial : Arg m i K Γ Zone →
      Gate m i K Γ (Global.Scene (Tips m i) (Fin i) K (Fin m) × (Fin m → Option ℕ)) (Fin m → ℕ)
  | advance : Gate m i K Γ (Global.Scene (Tips m i) (Fin i) K (Fin m) × (Fin m → ℕ))
      (Moved (Tips m i) (Fin i) K (Fin m))
  | high : Gate m i K Γ (Global.Scene (Tips m i) (Fin i) K (Fin m) ×
        Square (Tips m i) (Fin i) K × (Fin m → ℕ))
      (Moved (Tips m i) (Fin i) K (Fin m) × Square (Tips m i) (Fin i) K)
  | low : Arg m i K Γ Zone →
      Gate m i K Γ (Global.Scene (Tips m i) (Fin i) K (Fin m) × (Fin m → ℕ))
        (Moved (Tips m i) (Fin i) K (Fin m))

inductive Link (b : Book p) : Type → Type → Type 1
  | on (z : Listing.Label i) : Link b (atLabel b z).Source (atLabel b z).Target

def resolve (b : Book p) : {A B : Type} → Gate m i K Γ A B → Γ → Link b A B
  | _,_,.harvest,_ => .on .harvest
  | _,_,.rebuild,_ => .on .rebuild
  | _,_,.watch w,x => .on (.watch (w.val x))
  | _,_,.batch w,x => .on (.batch (w.val x))
  | _,_,.prepare w,x => .on (.prepare (w.val x))
  | _,_,.sizes,_ => .on .sizes
  | _,_,.individual,_ => .on .individual
  | _,_,.trial z,x => .on (.trial (z.val x))
  | _,_,.advance,_ => .on .advance
  | _,_,.high,_ => .on .high
  | _,_,.low z,x => .on (.low (z.val x))

end
end FastLDMI.Console
