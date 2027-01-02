import NR15.Flag.ParcelSlot

/-! The pale schedule is sorted and has at most one member
per light axis. -/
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

namespace Parcel
open Sight Echo
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {H V : Grid F} {P : Echo.Book F}
local notation "S₀" => ((M,ℓ) : Site F)
local notation "R₀" => (((S₀),N) : Root F)
local notation "P₀₀" => build (R₀)

include r sch

theorem at_slot (j : Fin L) : Sight.slot (S₀) j.val = (e₀ j).val.val := sch.slot _

theorem order (j : Fin L) :
    Pale.Layout r.sound (e₀ j).val (schedule (S₀) j.val) := by
  rw [schedule,core,lists,at_slot r sch]
  exact Pale.Layout.arranged r.same (r.more _)

theorem small (j : Fin L) : (schedule (S₀) j.val).1 ≤ #(Light r.sound (e₀ j).val) :=
  pale_count (order r sch j)

theorem limit_addr : offset (R₀) L ≤ 4*N := by
  rw [number,← Fin.sum_univ_eq_sum_range]
  have w : ∑ i : Fin L, extra (S₀) i.val ≤ 3*N := by
    simp only [extra,← Finset.mul_sum]
    have z : ∑ i, #(Light r.sound (e₀ i).val) ≤ N := total_dim e₀ false
    exact Nat.mul_le_mul_left 3 ((sum_le_sum (fun i _ => small r sch i)).trans z)
  change N + ∑ i : Fin L, extra (S₀) i.val ≤ _
  omega

theorem at_pale (j : Fin L) (h : t < extra (S₀) j.val) :
    N ≤ offset (R₀) j.val + t ∧ offset (R₀) j.val + t < 4*N ∧
      (P₀₀).2.2 (offset (R₀) j.val+t) = j.val := by
  have b := monotone (R₀) (show j.val+1 ≤ L from j.isLt)
  rw [advance] at b
  exact ⟨(base (R₀) j.val).trans (Nat.le_add_right _ _),
    (Nat.add_lt_add_left h _).trans_le (b.trans (limit_addr r sch)),
    pending (x:=(R₀)) (j.isLt.trans_eq sch.length.symm) h⟩

theorem at_extra (j : Fin L) : (P₀₀).1.2 j.val = (schedule (S₀) j.val,offset (R₀) j.val) :=
  slots (x:=(R₀)) (j.isLt.trans_eq sch.length.symm)

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
