import FastLDMI.Execution.Locals.Read
import FastLDMI.Execution.Locals.Seal
import FastLDMI.Execution.Locals.Invoke
import FastLDMI.Execution.Locals.Write

/-! # Local code without a function slot or a price field

Only a test may choose a branch. Array indices are obtained from the
stored axes. The body of a bind, a case or a loop is again a finite
program in this language. Extending its context adds one returned
value, one case payload or one current index. -/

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

inductive Plan (m i : ℕ) (K : Type) : Type → Type → Type 1 where
  | read {Γ A : Type} : Read m i K Γ A → Plan m i K Γ A
  | seal {Γ A : Type} : Seal m i K Γ A → Plan m i K Γ A
  | invoke {Γ A : Type} : Invoke m i K Γ A → Plan m i K Γ A
  | bind {Γ A B : Type} : Plan m i K Γ A → Plan m i K (Γ × A) B → Plan m i K Γ B
  | choose {Γ A : Type} : Source m i K Γ Bool →
      Plan m i K Γ A → Plan m i K Γ A → Plan m i K Γ A
  | view {Γ A B C : Type} : Source m i K Γ (A ⊕ B) →
      Plan m i K (Γ × A) C → Plan m i K (Γ × B) C → Plan m i K Γ C
  | left {Γ A : Type} : Plan m i K (Γ × (Tips m i)) A → Plan m i K Γ ((Tips m i) → A)
  | right {Γ A : Type} : Plan m i K (Γ × (Fin i)) A → Plan m i K Γ ((Fin i) → A)
  | selectLeft {Γ : Type} : Plan m i K (Γ × (Tips m i)) Bool → Plan m i K Γ (Finset (Tips m i))
  | selectRight {Γ : Type} : Plan m i K (Γ × (Fin i)) Bool → Plan m i K Γ (Finset (Fin i))
  | selectBoth {Γ : Type} : Plan m i K (Γ × (Axes (Tips m i) (Fin i))) Bool → Plan m i K Γ (Finset (Axes (Tips m i) (Fin i)))

variable [Field K] [DecidableEq K]

def Plan.eval (p : Bank m i K) : {Γ A : Type} → Plan m i K Γ A → Γ → Script p A
  | _,_,.read f,x => f.run p x
  | _,_,.seal f,x => f.run p x
  | _,_,.invoke f,x => f.run p x
  | _,_,.bind f g,x => Script.seq (f.eval p x) fun y => g.eval p (x,y)
  | _,_,.choose b f g,x => Script.choose (b.val p x) (fun _ => f.eval p x) (fun _ => g.eval p x)
  | _,_,.view v f g,x => Script.view (v.val p x) (fun y => f.eval p (x,y)) (fun z => g.eval p (x,z))
  | _,_,.left f,x => Script.table p.cfg.left fun j => f.eval p (x,j)
  | _,_,.right f,x => Script.table p.cfg.right fun j => f.eval p (x,j)
  | _,_,.selectLeft f,x => Script.mask p.cfg.left fun j => f.eval p (x,j)
  | _,_,.selectRight f,x => Script.mask p.cfg.right fun j => f.eval p (x,j)
  | _,_,.selectBoth f,x => Script.mask p.cfg.both fun j => f.eval p (x,j)

end
end FastLDMI.Locals
