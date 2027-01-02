import NR15.Root.TendWeigh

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

variable {s' : Stack}
include pal tag₀ sel paint w u
theorem advance_paid (d₀ : j ∈ slots) (idx : s.2 n = j)
    (z : (Tend.scan F δ).Runs (route,j) s' (fee+1))
    (div : 0 < s'.1 → (Cargo.divide δ J₁).Runs ((desk,s'),c₀) c₁ (fee+1))
    (zero : ¬0 < s'.1 → c₁ = c₀) :
    (advance δ J₁).Runs (((route,s),n),c₀,p,q)
      (c₁,p+Decay.arm e j,q+Decay.hubs h χ e j) (fee+1) := by
  have a := (mem_change.mp d₀).1
  have m := (mem_inter.mp a).2
  have o₀ := tag₀.first _ (sel (mem_inter.mp a).1) (mem_change.mp d₀).2
  have y := w.bounded _ m
  have d := w.yard.sub y (w.valid _ m).closed
  let x : Node F := (((route,s),n),c₀,p,q)
  let t₀ := blockAt b j
  have y₀ : slot x = j := idx
  have l : weigh x = (t₀,desk.2.1,f₀) := by rw [weigh,y₀]
  have a₀ : (profile t₀ desk.2.1 f₀).2 = Decay.hubs h χ e j :=
    heavy_count o₀ d (fun _ m => pal.old _ (y m)) (fun _ m => paint _ (y m))
  have a₁ := bounded u w d₀
  refine ⟨(x,s'),⟨rfl,?_⟩,((x,s'),profile t₀ desk.2.1 f₀),⟨rfl,?_,?_⟩,
    (((x,s'),profile t₀ desk.2.1 f₀),c₁),⟨rfl,?_⟩,?_,Nat.succ_pos _⟩
  · change (Tend.scan F δ).Runs (route,slot x) _ _
    rwa [y₀]
  · change _ = profile (weigh x).1 (weigh x).2.1 (weigh x).2.2
    rw [l]
  · change (weigh x).1.1 + 1 ≤ _
    rw [l]
    exact Nat.succ_le_succ (o₀.size.le.trans a₁)
  · change (if decide (0 < s'.1) = true then _ else _)
    split
    next q => exact div (of_decide_eq_true q)
    next q => exact ⟨zero (mt decide_eq_true q),Nat.succ_pos _⟩
  change (_,_,_) = (c₁,p + (weigh x).1.1,q + (profile t₀ desk.2.1 f₀).2)
  rw [l,a₀]
  simp only [t₀,o₀.size,Decay.arm]

end NR15.Root.Tend
