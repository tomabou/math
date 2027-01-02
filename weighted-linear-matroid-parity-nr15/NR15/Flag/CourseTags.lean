import NR15.Flag.CourseAll
import NR15.Flag.TagCost

/-! A single bounded number of visits suffices to retrieve
each tag, independent of the number of pale axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Course
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

def visits (N R : ℕ) := 2 + (quota R*18 + 4*(count N*R))

theorem bucket (b₀ : Level.Sound N x) (k : ℕ) :
    ∑ a ∈ univ.filter (fun a => lev b₀ a = k), darkSize b₀ a ≤ Level.count x := by
  let V := univ.filter (fun a => lev b₀ a = k)
  have m (a : Fold.Slot x) : a ∈ V ↔ lev b₀ a = k :=
    mem_filter.trans (and_iff_right (mem_univ _))
  exact (sum_subtype V m (darkSize b₀)).trans_le (light_black _ _)

theorem weight (b₀ : Level.Sound N x) :
    ∑ a, darkSize b₀ a ≤ count N * Level.count x := by
  have h : ∀ a ∈ (univ : Finset (Fold.Slot x)), lev b₀ a ∈ range (count N) :=
    fun a _ => mem_range.mpr (Nat.lt_succ_of_le (lev_le _ _))
  rw [← sum_fiberwise_of_maps_to h (darkSize b₀)]
  simpa using (sum_le_sum (s:=range (count N)) (fun k _ => bucket b₀ k))

theorem tag_bound (b₀ : Level.Sound N x) (a : Fold.Slot x) :
    2 + limit b₀ a ≤ visits N (Level.count x) := by
  have w : limit b₀ a ≤ ∑ b, Bottom.tax b₀ b :=
    sum_le_sum_of_subset (subset_univ _)
  refine Nat.add_le_add_left (w.trans ?_) _
  rw [show (∑ b, Bottom.tax b₀ b) = _ from
    sum_add_distrib (s:=univ) (f:=fun _ => 18) (g:=fun b => 4*darkSize b₀ b)]
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum]
  have c : Fintype.card (Fold.Slot x) ≤ quota (Level.count x) := by
    unfold Fold.Slot; rw [Fintype.card_fin]; exact Fold.cap b₀
  exact Nat.add_le_add (Nat.mul_le_mul_right _ c) (Nat.mul_le_mul_left 4 (weight b₀))

end Course
end Pass
end Bottom
end NR15.Flag.Ordered
