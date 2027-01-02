import NR15.Root.TendCast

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

def baseCost (m X : ℕ) (h : I → I) (χ : I → Bool) (e : ℕ → Role I F) (j : ℕ) :=
  tariff m X (Decay.arm e j) (Decay.hubs h χ e j)
local notation "fee" => baseCost (Prod.snd (Prod.fst desk)) X₀ h χ e j
include w
theorem small_bid (d₀ : j ∈ slots) (p : Q ⊆ piece) :
    bid desk.1.2 X₀ χ Q ≤ fee := by
  obtain ⟨a,b⟩ := Decay.smaller_pending (χ:=χ) w d₀ p
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ a)
    (Nat.mul_le_mul_left _ (dark_le.trans b)))

include u
theorem bounded (d₀ : j ∈ slots) : (origin).card ≤ fee := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 128 * TF.scale desk.1.2
    from Nat.mul_pos (by decide) (scale_one _)))
  exact (Nat.le_mul_of_pos_left _ ((Nat.succ_pos _).trans_le u.scale.cheap.1)).trans (Nat.le_add_right _ _)

include g mv sol p₀ color pal tag₀ sel
theorem evaluated (δ : 0 < ε) (d₀ : j ∈ slots) :
    ∃ Y₀ s', (scan F δ).Runs (route,j) s' (fee+1) ∧ Vault.Pointed o Y₀ s' ∧ ∃ L₀,
      Flag.Reached B k (piece) (jet) (piece) L₀ Y₀ := by
  obtain ⟨a,n₀⟩ := mem_change.mp d₀
  have t := tag₀.first _ (sel (mem_inter.mp a).1) n₀
  have l : Vault.Pointed o (piece) (gather (more route j)) :=
    points w.route pal (w.bounded _ (mem_inter.mp a).2) t
  let z := gather (more route j)
  have f : (more route j).2.1 + 1 ≤ fee + 1 :=
    Nat.succ_le_succ (t.size.le.trans (bounded u w d₀))
  have y {s'} (r : (Job.toggle (fun x => decide (0 < x.2.2.2.1)) (by circuit) (test F δ)
        (Job.step (fun _ => Stack.zero) (by circuit))).Runs (desk,ℒ,j,z) s' (fee+1)) :
        (scan F δ).Runs (route,j) s' (fee+1) :=
    ⟨((route,j),z),⟨rfl,rfl,f⟩,_,⟨rfl,Nat.succ_pos _⟩,r⟩
  by_cases h : (piece).Nonempty
  · obtain ⟨s',r,L,W',a,b⟩ := tested u g w mv sol p₀ color tag₀ sel δ d₀ l h
    refine ⟨W',s',y ?_,⟨pal.inj'.mono (fun _ t => w.stock (mem_inter.mp
      (mem_change.mp d₀).1).2 (a.narrow t)),b⟩,_,a⟩
    change (if decide (0 < z.1) = true then _ else _) 
    rw [decide_eq_true (lt_of_lt_of_eq (card_pos.mpr h) l.size.symm),ite_eq_left rfl]
    exact Job.mono _ r ((small_bid (desk:=desk) (X₀:=X₀) (χ:=χ) w d₀ (Subset.refl _)).trans (Nat.le_succ _))
  have eq := not_nonempty_iff_eq_empty.mp h
  refine ⟨∅,Stack.zero,y ?_,?_,[],?_⟩
  · change (if decide (0 < z.1) = true then _ else _)
    have b : z.1 = 0 := l.size.trans (by rw [eq,card_empty])
    rw [b,decide_eq_false (lt_irrefl _),ite_eq_right Bool.false_ne_true]
    exact ⟨rfl,Nat.succ_pos _⟩
  · simp [Vault.Pointed,Stack.Lists,Stack.zero,support]
  rw [eq]; exact .stop _ (fun _ h => False.elim (notMem_empty _ h))

end NR15.Root.Tend
