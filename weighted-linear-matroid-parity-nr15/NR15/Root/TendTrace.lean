import NR15.Root.TendOne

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

variable (v₀ : State B k ρ o χ U' W T N permit desk a₀ (Hall.change P V e) Y) (order : Stack.Lists s (Hall.change P V e))
    (time₀ : tick a₀.c + (∑ i ∈ Hall.change P V e, arm e i) < cap a₀.c)
include pal tag₀ sel paint w u g scr cs sound mv v₀ time₀ order
set_option maxHeartbeats 1200000 in
theorem trace (bound : n ≤ s.1) (eq : D = prefixN) :
    ∃ a₁ : Stroll.Place I F,
      Job.Trace (advance δ J₁) (route,s) (a₀.c,0,0) n
        (a₁.c,areaS D,hubsS D) (1 + costS D) ∧
      state a₁ (slots \ D) Y ∧ a₁.S = a₀.S ∪ pending D Y ∧
      Flow post a₀.c a₁.c (areaS D) (hubsS D) ∧
      a₁.p ≤ a₀.p + areaS D ∧ a₁.q ≤ a₀.q + hubsS D ∧
      areaS D + left k a₁.S a₁.V a₁.e ≤ left k a₀.S a₀.V a₀.e + leftS D ∧
      hubsS D + right k χ a₁.S a₁.V a₁.e ≤ right k χ a₀.S a₀.V a₀.e + rightS D := by
  induction n generalizing D with
  | zero =>
    rw [show D = ∅ by simp [eq,Stack.front,support]]
    simp only [sdiff_empty,sum_empty,pending,biUnion_empty,union_empty,add_zero,zero_add]
    exact ⟨a₀,.nil,v₀,rfl,.refl v₀.rack.packed.layout.short,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    let j := s.2 n
    let L₀ := support (s.front n)
    have r : j ∈ slots := order.get bound
    have h₁ : j ∉ L₀ := order.fresh bound
    have q₀ : D = insert j L₀ := eq.trans (Stack.front_succ ..)
    have b₁ : D ⊆ slots := by
      rw [eq]
      intro i m
      obtain ⟨k,g,rfl⟩ := mem_image.mp m
      exact order.get ((mem_range.mp g).trans_le bound)
    obtain ⟨a₁,t₁,v₁,r₁,f₁,p₁,q₁,l₁,c₁⟩ := ih (Nat.le_of_succ_le bound) (D:=L₀) rfl
    have t₂ : tick a₁.c + arm e j < cap a₁.c := by
      rw [f₁.cap]
      have d₀ : areaS D ≤ areaS slots := sum_le_sum_of_subset_of_nonneg b₁
        (fun _ _ _ => Nat.zero_le _)
      rw [q₀,sum_insert h₁] at d₀
      have := f₁.steps
      omega
    have d : slots \ L₀ = insert j (slots \ D) := by
      ext i
      by_cases e : i = j
      · simp [e,r,h₁]
      simp [q₀,e]
    obtain ⟨a₂,t₃,v₂,r₂,f₂,p₂,q₂,l₂,c₂⟩ :=
      one (p:=areaS L₀) (q:=hubsS L₀) u g w mv pal tag₀ sel paint scr cs sound v₁ r
        (s:=s) (n:=n) rfl d (by simp [q₀]) t₂
    have area : areaS D = areaS L₀ + arm e j := by rw [q₀,sum_insert h₁,add_comm]
    have hubs₀ : hubsS D = hubsS L₀ + hubs h χ e j := by rw [q₀,sum_insert h₁,add_comm]
    have cost : 1 + costS D = 1 + costS L₀ + (baseCost post X₀ h χ e j + 1) := by
      rw [q₀,sum_insert h₁,add_comm (_+1) (costS L₀),add_assoc]
    rw [area,hubs₀,cost]
    refine ⟨a₂,.push t₁ t₃,v₂,?_,f₁.trans f₂,by omega,by omega,?_,?_⟩
    · rw [r₂,r₁,q₀,pending,pending,biUnion_insert,union_assoc,union_comm _ (Y j)]
    · rw [q₀,sum_insert h₁]
      omega
    rw [q₀,sum_insert h₁]
    omega

end NR15.Root.Tend
