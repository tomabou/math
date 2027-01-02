import NR15.Root.TendScan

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

include u g w
theorem small (_d : j ∈ slots) (p : j ∈ V) (m : (piece).Nonempty) :
    Cargo.Capped ε X₀ r₀ desk χ (piece) :=
  ⟨u.scale,(card_le_card ((w.stock p).trans g)).trans_lt u.office.large,
    (card_le_card (filter_subset_filter _ (w.stock p))).trans u.small,m⟩

include mv sol p₀ color tag₀ sel
theorem tested (δ : 0 < ε) (d₀ : j ∈ slots)
    (l : Vault.Pointed o (piece) s) (r₁ : (piece).Nonempty) :
    ∃ s', (test F δ).Runs (desk,ℒ,j,s) s' (sum) ∧ ∃ L₀ Y₀,
      Flag.Reached B k (piece) (jet) (piece) L₀ Y₀ ∧ Stack.Lists s' (Y₀.image o) := by
  obtain ⟨a,m₀⟩ := mem_change.mp d₀
  have p := (mem_inter.mp a).2
  have y := (w.stock p).trans g
  have d := u.thin (w.stock p)
  have b₀ := d.office.prep y (w.stored p) l
  have c := small u g w d₀ p r₁
  obtain ⟨α,z⟩ := tag₀.tone _ (sel (mem_inter.mp a).1) m₀
  have f₀ : Hubs.MonoRow χ α (trim (chosen e j) (weight e j)) := by
    intro i b
    have m : i ∈ chosen e j := by_contra fun n => b (trim_on _ _ i n)
    rw [trim_in m] at b
    exact z i b
  obtain ⟨a,v₀⟩ := sol.cast color b₀ ((w.stock p).trans p₀) l a f₀ mv.rays
  have r₂ := d.office.priced c y l δ
  refine ⟨_,⟨((desk,ℒ,j,_),_),⟨rfl,r₂⟩,(_,Ledger.inspect ℒ j _),⟨rfl,rfl,?_⟩,
    _,⟨rfl,c.plus⟩,_,Job.mono _ a (cost c),rfl,c.plus⟩,v₀⟩
  exact (Nat.succ_le_succ l.size.le).trans c.base

end NR15.Root.Tend
