import NR15.Flag.PassPipe
import NR15.Tier.FoldBudget
import NR15.Tier.FoldLight

/-! The only dimensional input to the aggregate replay bound is
the disjointness of the fresh axes and the number of slots. -/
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
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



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


def quota (R : ℕ) := 5*R+2
def dim (N R : ℕ) (u : Bool) := if u then R else N
def allowance (N R : ℕ) (u : Bool) :=
  (dim N R u + 2*quota R) * (NR15.Root.TF.scale N + 9)
def bulk (b₀ : Level.Sound N x) (a : Fold.Slot x) (u : Bool) :=
  #(shade x (Light b₀ a) u)

theorem length_cap (e : Fin L ≃ Fold.Bucket b₀ ℓ) : L ≤ quota (Level.count x) := by
  have u := Fintype.card_le_of_injective (fun j => (e j).val)
    (fun i j h => e.injective (Subtype.ext h))
  have v : L ≤ (Level.directory x).1 := by simpa [Fold.Slot] using u
  exact v.trans (Fold.cap b₀)

theorem total_dim (e : Fin L ≃ Fold.Bucket b₀ ℓ) (u : Bool) :
    ∑ i : Fin L, bulk b₀ (e i).val u ≤ dim N (Level.count x) u := by
  rw [Equiv.sum_comp e (fun a => bulk b₀ a.val u)]
  cases u
  · exact light_all _ _
  exact light_black _ _

theorem share (i : Fin L) (e : Fin L ≃ Fold.Bucket b₀ ℓ) (u : Bool) (n : ℕ) :
    #(inputs e n u i.val) + outlay e u i.val ≤
      (bulk b₀ (e i).val u + 2) * (NR15.Root.TF.scale N+9) := by
  rw [inputs,dite_eq_left i.isLt,outlay,dite_eq_left i.isLt]
  apply le_trans (Nat.add_le_add_right card_image_le _)
  change bulk b₀ (e i).val u +
    ((bulk b₀ (e i).val u+2)*(NR15.Root.TF.scale N+6) +
      (if u then 0 else 2*#(Light b₀ (e i).val))) ≤ _
  let b := bulk b₀ (e i).val u
  have y : (if u then 0 else 2*#(Light b₀ (e i).val)) ≤ 2*b := by
    cases u
    · exact le_rfl
    exact Nat.zero_le _
  rw [Nat.mul_add _ _ 6,Nat.mul_add _ _ 9]
  unfold b at y
  omega

theorem affordable (e : Fin L ≃ Fold.Bucket b₀ ℓ) (u : Bool) (n : ℕ) (h : t ≤ L) :
    Pipe.amount t (outlay e u) (inputs e n u) ≤ allowance N (Level.count x) u := by
  apply le_trans (sum_le_sum_of_subset (range_mono h))
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans (sum_le_sum (fun i _ => share i e u n)) ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm L]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (total_dim e u)
    (Nat.mul_le_mul_left _ (length_cap e)))

include z₀ run in
theorem compact {W₀ : Script.Track F} (m : t₀ + W₀.1 ≤ t)
    (h : ∀ i < W₀.1, W₀.2 i = actions G u₁ (t₀+i)) :
    Script.Compact W₀ (allowance N (Level.count x) u₁) := by
  obtain ⟨U,p⟩ := coherent z₀ run u₁
  exact Pipe.compact p m h (injective_names run) (affordable _ _ _ run.segment)

end Pass
end Bottom
end NR15.Flag.Ordered
