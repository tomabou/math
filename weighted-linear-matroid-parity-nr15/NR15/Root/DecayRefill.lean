import NR15.Root.DecaySelected

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

variable {Z : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (cs : Casts B k (change P V e) (reserve k T e) (fun i => K *ᵥ v i) Y)

local notation "s'₀" => axesNext k T e P V J
local notation "v'₀" => liveNext k T e P V J
local notation "e'₀" => current k T e P
local notation "slots" => change P V e
local notation "dead" => groups e slots

variable {A A₁ C W : Finset I} {R₁ R₂ V₁ V₂ : Finset ℕ} {e₁ e₂ : ℕ → Role I F}
    {W₁ : Finset I}
def arm (e : ℕ → Role I F) (j : ℕ) := (e j).area.card
def hubs (h : I → I) (χ : I → Bool) (e : ℕ → Role I F) (j : ℕ) :=
  (rich h χ (e j).area).card

theorem even (n p m : ℕ) (g : p ≤ n) (h : 0 < m) :
    n + p * (m-1) ≤ n*m := by
  have e := Nat.mul_le_mul_right (m-1) g
  rw [Nat.mul_sub_left_distrib n m 1,mul_one] at e
  have q := Nat.le_mul_of_pos_right n h
  omega

theorem extend (a : File B k ρ A W R₁ V₁ e₁)
    (b : File B k ρ (A ∪ C) W R₂ V₂ e₂)
    (d₁ : Successor k (C.card/2) R₁ V₁ V₂ e₁ e₂) (r : Disjoint A C)
    (n : C.card ≤ Q.card) (u : ¬ ∃ x, UnitStar h x Q) (m : A₁ ⊆ A)
    (q : W₁ ⊆ C) (v : W₁.card ≤ i) :
    i + value k V₂ e₂ (A₁ ∪ W₁) ≤ value k V₁ e₁ A₁ + i*height h Q := by
  have v₀ : value k V₂ e₂ A₁ = value k V₁ e₁ A₁ :=
    sum_congr rfl fun _ p => kept a b d₁ (m p)
  have v₁ : value k V₂ e₂ W₁ ≤ W₁.card * (height h Q-1) := by
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x p
    obtain ⟨j,_,g,y,s⟩ := made a b d₁ r (q p)
    rw [y]
    have t : Simple k (Q.card/2) (e₂ j).area :=
      s.imp_left (fun c => c.trans (Nat.div_le_div_right n))
    have := height_drop u t ⟨_,g⟩
    omega
  have v₂ : value k V₂ e₂ (A₁ ∪ W₁) = value k V₂ e₂ A₁ + value k V₂ e₂ W₁ :=
    sum_union (r.mono m q)
  rw [v₂,v₀]
  have := even i _ _ v (height_pos (h:=h) (Q:=Q))
  omega

include w
theorem smaller_pending (p : j ∈ slots) (f : C ⊆ reserve k T e j) :
    C.card ≤ arm e j ∧ (rich k χ C).card ≤ hubs h χ e j := by
  have r := (w.valid _ (mem_inter.mp (mem_change.mp p).1).2).closed
  exact ⟨(card_le_card f).trans (card_carry w.route r),
    (card_le_card (rich_mono f)).trans (rich_carry w.route r)⟩

include mv cs

theorem gains (p : j ∈ slots) (closed : AllOrNone k (Y j)) (r : Disjoint A (Y j))
    (a : File B k ρ A W R₁ V₁ e₁)
    (b : File B k ρ (A ∪ Y j) W R₂ V₂ e₂)
    (d₁ : Successor k ((Y j).card/2) R₁ V₁ V₂ e₁ e₂) (v : (Y j).Nonempty) :
    arm e j + left k (A ∪ Y j) V₂ e₂ ≤ left k A V₁ e₁ + chunk h e j ∧
    hubs h χ e j + right k χ (A ∪ Y j) V₂ e₂ ≤ right k χ A V₁ e₁ + ink h χ e j := by
  obtain ⟨s,t⟩ := smaller_pending (χ:=χ) w p (cs.sub p)
  have u := many w mv cs p v closed
  refine ⟨extend a b d₁ r s u (Subset.refl A) (Subset.refl _) s,?_⟩
  unfold right
  rw [rich_union]
  exact extend a b d₁ r s u (rich_sub ..) (rich_sub ..) t

end NR15.Root.Decay
