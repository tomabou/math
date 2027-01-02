import NR15.Root.TendStep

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
structure State (B : Matrix I I F) (k : I → I) (ρ o : I → ℕ) (χ : I → Bool)
    (U' W T : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop) (desk : Cargo.Desk F)
    (a : Stroll.Place I F) (D : Finset ℕ) (Y : ℕ → Finset I) : Prop where
  rack : Rack B k ρ o χ a.S U' W N permit desk a.R a.V a.H a.e a.g a.c a.p a.q
  rest : Remaining B k a.S T U' a.V a.e D Y
local notation "state" => State B k ρ o χ U' W T N permit desk
local notation "xp" => arm e j
local notation "xq" => hubs h χ e j
local notation "post" => Prod.snd (Prod.fst desk)

include pal tag₀ sel paint w u g scr cs sound mv
theorem one (v₀ : state a₀ D Y) (d₀ : j ∈ slots) (idx : s.2 n = j)
    (eq : D = insert j D') (abs : j ∉ D')
    (time : tick a₀.c + xp < cap a₀.c) :
    ∃ a₁ : Stroll.Place I F, (advance δ J₁).Runs (((route,s),n),a₀.c,p,q) (a₁.c,p+xp,q+xq) (fee+1) ∧
      state a₁ D' Y ∧ a₁.S = a₀.S ∪ Y j ∧
      Flow post a₀.c a₁.c xp xq ∧
      a₁.p ≤ a₀.p + xp ∧ a₁.q ≤ a₀.q + xq ∧
      xp + left k a₁.S a₁.V a₁.e ≤ left k a₀.S a₀.V a₀.e + chunk h e j ∧
      xq + right k χ a₁.S a₁.V a₁.e ≤ right k χ a₀.S a₀.V a₀.e + Decay.ink h χ e j := by
  have f := v₀.rack.packed.surface.toFile
  have u₀ : j ∈ D := eq.symm ▸ mem_insert_self ..
  have t := v₀.rest.fits f g u₀
  obtain ⟨z,r,point⟩ := scr j d₀
  obtain ⟨d,e₀⟩ := smaller_pending (χ:=χ) w d₀ (cs.sub d₀)
  by_cases pos : (Y j).Nonempty
  · have more := v₀.rack.divide (u.thin ((cs.sub d₀).trans (w.stock (mem_inter.mp (mem_change.mp d₀).1).2))) t (lt_of_le_of_lt (Nat.add_le_add_left d _) time)
      sound δ (v₀.rest.part j u₀) point pos
    obtain ⟨c',R',V',H',e',g',run,rack,flow,succ⟩ := more
    let a' : Stroll.Place I F := ⟨a₀.S ∪ Y j,R',V',H',e',g',c',a₀.d,a₀.p+(Y j).card,
      a₀.q+(dark χ (Y j)).card⟩
    have f₁ := rack.packed.surface.toFile
    refine ⟨a',advance_paid u w pal tag₀ sel paint d₀ idx r (fun _ =>
        (Cargo.divide δ J₁).mono run (Nat.succ_le_succ (small_bid w d₀ (cs.sub d₀)))) ?_,
      ⟨rack,v₀.rest.next f eq abs f₁ succ⟩,rfl,flow.weaken d e₀,
      Nat.add_le_add_left d _,Nat.add_le_add_left (dark_le.trans e₀) _,
      gains w mv cs d₀ (v₀.rest.part j u₀) (v₀.rest.off j u₀) f f₁ succ pos⟩
    intro h₀
    exact (h₀ (point.size.symm ▸ card_pos.mpr pos)).elim
  have z₀ := not_nonempty_iff_eq_empty.mp pos
  have ext₀ := v₀.rest.next f eq abs (by rw [z₀,union_empty];exact f :
      File B k ρ (a₀.S ∪ Y j) U' a₀.R a₀.V a₀.e) (Successor.refl ..)
  rw [z₀,union_empty] at ext₀
  refine ⟨a₀,advance_paid u w pal tag₀ sel paint d₀ idx r ?_ (fun _ => rfl),
    ⟨v₀.rack,ext₀⟩,by rw [z₀,union_empty],
    (Flow.refl v₀.rack.packed.layout.short).weaken (Nat.zero_le _) (Nat.zero_le _),
    Nat.le_add_right ..,Nat.le_add_right ..,?_,?_⟩
  · simp [point.size,z₀]
  · rw [add_comm]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ height_pos) _
  rw [add_comm]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ height_pos) _

end NR15.Root.Tend
