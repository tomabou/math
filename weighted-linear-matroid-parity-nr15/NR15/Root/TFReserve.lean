import NR15.Root.TFDepth

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

def high (χ : I → Bool) (G : Finset I) (d l : ℕ) (T : Finset I) :=
  170000000*d*(T \ G).card*R χ*l^3
def seats (l n : ℕ) := 20*(l+1)*n
def allowance (χ : I → Bool) (G : Finset I) (d l : ℕ) (T : Finset I) :=
  high χ G d l T + seats l T.card

def carries (G : Finset I) (χ : I → Bool) (d : ℕ) (T : Finset I) (u : Kit F) :=
  u.2.2.1.1 + (T \ G).card*(2*d) ≤ Loom.quota G*(2*d) ∧
  u.2.2.2.1 + (dark χ (T \ G)).card*(2*d) ≤ darkQuota χ G*(2*d)

def permitted (G : Finset I) (χ : I → Bool) (d : ℕ) (S : Finset I) (v : Batch F) :=
  v.2.2.1.1 ≤ (S \ G).card*(2*d) ∧
  v.2.2.2.1 ≤ (dark χ (S \ G)).card*(2*d)

theorem cuts (r : S ⊆ T) : S.card + (T \ S).card = T.card := by
  rw [card_sdiff_of_subset r,Nat.add_sub_of_le (card_le_card r)]

theorem extras (r : S ⊆ T) (G : Finset I) :
    (S \ G).card + ((T \ S) \ G).card = (T \ G).card := by
  rw [show (T \ S) \ G = (T \ G) \ (S \ G) from by ext; simp; tauto]
  exact cuts (sdiff_subset_sdiff r (Subset.refl _))

theorem extras_dark (r : S ⊆ T) (G : Finset I) (χ : I → Bool) :
    (dark χ (S \ G)).card + (dark χ ((T \ S) \ G)).card = (dark χ (T \ G)).card := by
  rw [show dark χ ((T \ S) \ G) = dark χ (T \ G) \ dark χ (S \ G) from by
    ext; simp only [dark,mem_filter,mem_sdiff]; tauto]
  exact cuts (Partition.dark_le _ (sdiff_subset_sdiff r (Subset.refl _)))

theorem carries.step {B : Batch F}
    (a : carries G χ d T u) (b : permitted G χ d S B) (r : S ⊆ T) :
    carries G χ d (T \ S) (accept u B) := by
  obtain ⟨x,y⟩ := a
  rw [← extras r,Nat.add_mul] at x
  rw [← extras_dark r,Nat.add_mul] at y
  obtain ⟨v,w⟩ := b
  simp only [carries,accept,Seat.join,joined_size]
  omega

theorem allowance_step (r : S ⊆ T) :
    allowance χ G d n T = allowance χ G d n S + allowance χ G d n (T \ S) := by
  unfold allowance high seats
  conv_lhs => rw [← extras r,← cuts r]
  ring

end NR15.Root.TF
