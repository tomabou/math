import NR15.Height.Peak
import NR15.Height.Bound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}
variable {S : Finset ℕ} {off : ℕ → ℤ}
variable {J : Type} {C : Finset J} {pieces : J → Finset ℕ} {times : J → ℕ → ℤ}

theorem sum_surcharge (w : Limited κ α X a) (d : Set.PairwiseDisjoint (↑C) pieces)
    (g : ∀ z ∈ C, Chain κ X (pieces z) (times z)) :
    ((∑ z ∈ C, surcharge κ (pieces z) (times z):ℕ):ℤ) ≤ a := by
  let q := fun z => choice κ (pieces z) (times z)
  let k := fun z => hits κ (pieces z) (times z) (q z) - 4
  let R := C.filter fun z => 0 ≤ k z
  have y : (↑R : Set J) ⊆ ↑C := fun _ v => (mem_filter.mp v).1
  have l : ∑ z ∈ R, k z ≤ a := limited_sum (C:=R) w (fun _ hz _ hu e => d (y hz) (y hu) e) (fun z v => g z (y v)) q
  rw [Nat.cast_sum]
  refine le_trans (le_of_eq ?_) l
  change ∑ z ∈ C, ((k z).toNat:ℤ) = _
  unfold R; rw [sum_filter]
  exact sum_congr rfl (fun z _ => by split <;> omega)

theorem certificate (e : Kept κ.Known b₀ 0 α π p s P B) (n : κ.count = α.nodes)
    (d : ∀ cut, Chosen κ cut α X → score (beginAt κ) cut α 0 none ≤ a) :
    Limited κ α X a :=
  fun cut g => (tally_bound e n cut).trans (d _ g)

theorem total (e : Kept κ.Known b₀ 0 α π p s P B) (n : κ.count = α.nodes)
    (d : ∀ cut, Chosen κ cut α X → score (beginAt κ) cut α 0 none ≤ a)
    (b : Set.PairwiseDisjoint (↑C) pieces)
    (g : ∀ z ∈ C, Chain κ X (pieces z) (times z)) :
    ∑ z ∈ C, surcharge κ (pieces z) (times z) ≤ a.toNat := by
  have := sum_surcharge (certificate e n d) b g
  omega


end NR15.Height
