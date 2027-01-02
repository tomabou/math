import NR15.Flag.SightIndex

/-! Combining the three cases of the output address map after
a replay on arbitrary probes. -/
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

namespace Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
include r sch p
local notation "B₁" => ((M,ℓ),G)

def combine (q : ℕ) (a b : F) (v : Mem F) :=
  if q = 0 then a else if q = 1 then b else v (q-2)

omit r sch p in
theorem freeze (g : ∀ j, i ∉ Body b₀ (e j).val) (mov : Moving b₀ ℓ ξ ψ)
    (sec : Secured b₀ ℓ ξ) (u : Erasing e φ L) :
    φ 0 (ψ i) = φ L (ψ i) := by
  suffices q : ∀ k ≤ L, φ k (ψ i) = φ L (ψ i) from q _ (Nat.zero_le _)
  intro k l
  induction l using Nat.decreasingInduction with
  | self => rfl
  | of_succ k v ih =>
    let j : Fin L := ⟨k,v⟩
    have w : ψ i (hub b₀ (e j).val) = 0 := by
      by_contra d
      exact mov.outside sec (fun ⟨t,h⟩ => g t h) d _ (home _ _)
    change φ j.val (ψ i) = _
    rw [u j v,Direct.intact w]
    exact ih

theorem combine_ok (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound (ℓ+1) ξ)
    (u : Erasing e₀ φ L) (c : Ready e₀ n ξ γ ψ u₁ φ L Y)
    (b : Needs x u₁ i) :
    combine (modes (B₁) i.val) (φ 0 (ψ i)) (φ L (axis F i)) Y =
      φ L (rise e₀ ψ ξ i) := by
  by_cases g : ∃ j, i ∈ Body r.sound (e₀ j).val
  · obtain ⟨j,h⟩ := latest g
    rw [activity r sch p h,recent h]
    have k := sec _ ((e₀ j).property.trans_lt (Nat.lt_succ_self _))
    by_cases a : i = hub r.sound (e₀ j).val
    · rw [ite_eq_left a,a,k.1]; rfl
    rw [ite_eq_right a]
    have e := c.past j j.isLt (.inr (h.terminal sch)) i ⟨h.1,a,b⟩
    rw [combine,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,e]
    exact h.outer sch (fun i m => (k.2 _ h.1 _ m).1) u
  rw [inactivity r sch p g,idle g]
  exact freeze (fun j t => g ⟨j,t⟩) mov
    (fun a l => sec a (l.trans (Nat.lt_succ_self _))) u

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
