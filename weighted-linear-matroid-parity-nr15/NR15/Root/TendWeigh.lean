import NR15.Root.StrollPlace
import NR15.Root.TendRemain
import NR15.Root.StrollPeek

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

variable (u : Cargo.Open B k ρ o χ W T N permit ε X₀ r₀ desk) (g : T ⊆ W)
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (sol : Ledger.Solved o K A P V v ℒ)
    (p₀ : T ⊆ A) (color : Graded K χ Bool.not)
    (pal : Palette o S T h k f₀ desk.2.2.1 L)
    (tag₀ : Labels o χ m e H r E b)
    (sel : P ⊆ H)
local notation "route" => (desk,(f₀,L),b,ℒ)
local notation "piece" => reserve k T e j
local notation "origin" => Role.area (e j)
local notation "jet" => K *ᵥ v j
local notation "sum" => bid (Prod.snd (Prod.fst desk)) X₀ χ (piece)
local notation "slots" => Hall.change P V e

local notation "fee" => baseCost (Prod.snd (Prod.fst desk)) X₀ h χ e j

open Stroll
variable {a₀ a₁ a₂ : Stroll.Place I F} {D D' D₀' D₁ : Finset ℕ}
    (paint : Vault.Paint o χ S desk.2.1)
    (scr : Scripts δ o h χ e V P Y X₀ (desk,(f₀,L),b,ℒ))
    (cs : Casts B k (Hall.change P V e) (reserve k T e) (fun i => K *ᵥ v i) Y)
    (sound : TF.Sound F J₁)
abbrev Bundle (F : Type) := Brief F × Stack
abbrev Pack (F : Type) := Cargo.Canvas F × ℕ × ℕ
abbrev Node (F : Type) := (Bundle F × ℕ) × Pack F
def slot (x : Node F) := x.1.1.2.2 x.1.2
def weigh (x : Node F) : Stroll.NameList :=
  let r := x.1.1.1
  (blockAt r.2.2.1 (slot x),r.1.2.1,r.2.1.1)
def feeStep (x : Node F) := x.2.2.1 + (weigh x).1.1
def carryStep (x : Node F) (m : Survey) := x.2.2.2 + m.2
def advance (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job.Body F (Bundle F) (Pack F) :=
  ((Tend.scan F δ).along (fun x : Node F => (x.1.1.1,slot x)) (by circuit)).seq <|
    ((Job.fast _ _ quick_profile).along (fun x => weigh x.1) (by circuit)).seq <|
      ((Job.toggle (fun x => decide (0 < x.1.2.1)) (by circuit)
          (Cargo.divide δ J) (Job.step Prod.snd (by circuit))).along
        (fun x => ((x.1.1.1.1.1.1,x.1.2),x.1.1.2.1)) (by circuit)).seq <|
      Job.step (fun x => (x.2,feeStep x.1.1.1,carryStep x.1.1.1 x.1.2)) (by circuit)

end NR15.Root.Tend
