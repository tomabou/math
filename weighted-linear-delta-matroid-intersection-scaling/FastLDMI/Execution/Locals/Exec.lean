import FastLDMI.Execution.Locals.Plan
import FastLDMI.Execution.Locals.Completed

/-! # Finite evaluation with no clock and no precomputed table

Every local output is fixed by the rule for its operation. For array
operations each recursive premise is a computation at one index. A
subsequent rule cannot inspect the tape of such a premise. -/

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

variable [Field K] [DecidableEq K]

def Plan.Exec (p : Bank m i K) :
    {Γ A : Type} → Plan m i K Γ A → Γ → A → Tape m i K → Prop
  | _,_,.read f,x,y,l => y = (f.run p x).value ∧ l = (f.run p x).tape
  | _,_,.seal f,x,y,l => y = (f.run p x).value ∧ l = (f.run p x).tape
  | _,_,.invoke f,x,y,l =>
      let u := f.target p x
      y = (Boundary.run p u).val ∧ l = [.method u]
  | _,_,.bind f g,x,y,l =>
      ∃ z a b, f.Exec p x z a ∧ g.Exec p (x,z) y b ∧ l = a ++ .unit .store :: b
  | _,_,.choose b f g,x,y,l =>
      ∃ t, (if b.val p x then f.Exec p x y t else g.Exec p x y t) ∧
        l = .unit .load :: .unit .branch :: t
  | _,_,.view v f g,x,y,l =>
      ∃ t, Sum.elim (fun u => f.Exec p (x,u) y t) (fun w => g.Exec p (x,w) y t) (v.val p x) ∧
        l = .unit .tag :: .unit .branch :: .unit .load :: t
  | _,_,.left f,x,y,l =>
      Written p.cfg.left (fun j => f.Exec p (x,j)) (fun j => some (y j)) l
  | _,_,.right f,x,y,l =>
      Written p.cfg.right (fun j => f.Exec p (x,j)) (fun j => some (y j)) l
  | _,_,.selectLeft f,x,y,l =>
      Written p.cfg.left (fun j => f.Exec p (x,j)) (bitsOf y) l
  | _,_,.selectRight f,x,y,l =>
      Written p.cfg.right (fun j => f.Exec p (x,j)) (bitsOf y) l
  | _,_,.selectBoth f,x,y,l =>
      Written p.cfg.both (fun j => f.Exec p (x,j)) (bitsOf y) l

end
end FastLDMI.Locals
