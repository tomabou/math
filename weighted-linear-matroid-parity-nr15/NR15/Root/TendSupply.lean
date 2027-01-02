import NR15.Root.TendTrace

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

open Decay
variable {U' : Finset I}
local notation "state" => State B k ρ o χ U' W T N permit desk
local notation "xp" => arm e j
local notation "xq" => hubs h χ e j
local notation "post" => Prod.snd (Prod.fst desk)

local notation "prefixN" => support (Stack.front s n)
local notation "areaS" A₃:max => (∑ i ∈ A₃, arm e i)
local notation "hubsS" A₃:max => (∑ i ∈ A₃, hubs h χ e i)
local notation "costS" A₃:max => (∑ i ∈ A₃, (baseCost post X₀ h χ e i + 1))
local notation "leftS" A₃:max => (∑ i ∈ A₃, chunk h e i)
local notation "rightS" A₃:max => (∑ i ∈ A₃, Decay.ink h χ e i)

def supply (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Bundle F × Cargo.Canvas F) (Pack F) :=
  ((Job.fast _ _ quick_queue).along (fun x => (x.1.1.2.2.1,x.1.2)) (by circuit)).seq <|
    (Job.step (fun x => (((x.1.1.1,x.2),x.2.1),x.1.2,0,0)) (by circuit)).seq
      (Job.cycle (advance δ J))
variable (v₀ : State B k ρ o χ U' W T N permit desk a₀ (Hall.change P V e) Y)
    (order : Stack.Lists s P)
    (time₀ : tick a₀.c + (∑ i ∈ Hall.change P V e, arm e i) < cap a₀.c)
include pal tag₀ sel paint w u g scr cs sound mv v₀ time₀ order
theorem supplied :
    ∃ a₁ : Stroll.Place I F,
      (supply δ J₁).Runs ((route,s),a₀.c) (a₁.c,areaS slots,hubsS slots)
        (P.card + 1 + tariff post X₀ (areaS slots) (hubsS slots)) ∧
      state a₁ ∅ Y ∧ a₁.S = a₀.S ∪ pending slots Y ∧
      Flow post a₀.c a₁.c (areaS slots) (hubsS slots) ∧
      a₁.p ≤ a₀.p + areaS slots ∧ a₁.q ≤ a₀.q + hubsS slots ∧
      areaS slots + left k a₁.S a₁.V a₁.e ≤ left k a₀.S a₀.V a₀.e + leftS slots ∧
      hubsS slots + right k χ a₁.S a₁.V a₁.e ≤ right k χ a₀.S a₀.V a₀.e + rightS slots := by
  have o := queued w tag₀ sel order
  obtain ⟨a₁,tr,st,x⟩ := trace u g w mv pal tag₀ sel paint scr cs sound v₀ o time₀
    le_rfl (D:=slots) o.1.symm
  rw [sdiff_self] at st
  have p : 0 < P.card + 1 + tariff post X₀ (areaS slots) (hubsS slots) :=
    Nat.add_pos_left (Nat.succ_pos _) _
  refine ⟨a₁,⟨(((route,s),a₀.c),queue b s),⟨rfl,rfl,?_⟩,
    (((route,queue b s),(queue b s).1),a₀.c,0,0),⟨rfl,p⟩,
    (Job.cycle (advance δ J₁)).mono tr.run ?_⟩,st,x⟩
  · exact (Nat.succ_le_succ order.2.le).trans (Nat.le_add_right ..)
  have c : (slots).card ≤ P.card := card_le_card fun _ m =>
    (mem_inter.mp (mem_change.mp m).1).1
  simp only [baseCost,tariff,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← Finset.mul_sum]
  omega

end NR15.Root.Tend
