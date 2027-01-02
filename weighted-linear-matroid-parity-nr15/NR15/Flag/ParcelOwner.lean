import NR15.Flag.ParcelProfile

/-! Each active light axis is written at exactly one time. -/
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
theorem lights (j : Fin L) :
    Names (Fold.light (lists (S₀) j.val)) (Light r.sound (e₀ j).val) :=
  Sight.listed (u₁:=false) r sch j

theorem own (g : i ∈ Light r.sound (e₀ i₀).val) :
    (P₀₀).2.1 i.val = i₀.val := by
  let f := fun l => Fold.light (lists (S₀) l)
  have l (k : ℕ) (h : i₀.val < k) (v : k ≤ L) :
      (partialAt (R₀) k).2.1 i.val = i₀.val := by
    induction k with
    | zero => omega
    | succ k ih =>
      let j : Fin L := ⟨k,v⟩
      rw [step]
      change scatter (f k).1 (f k).2 (fun _ => k) (partialAt (R₀) k).2.1 i.val = _
      by_cases e : i₀.val = k
      · obtain ⟨q,m,y⟩ := NR15.Root.DNS.Stack.Lists.exists
          (lights r sch i₀) (mem_image_of_mem _ g)
        subst k
        rw [← y]
        exact scatter_on m (fun _ _ _ => rfl)
      have b : i₀.val < k := by omega
      refine (scatter_off ?_).trans (ih b (Nat.le_of_succ_le v))
      intro q w t
      obtain ⟨a,q₀,f₀⟩ := mem_image.mp (NR15.Root.DNS.Stack.Lists.get (lights r sch j) w)
      have t₀ : i = a := Fin.ext (t.trans f₀.symm)
      have a₀ : i₀ = j := e₀.injective (Subtype.ext (light_unique g (t₀.symm ▸ q₀)
        ((e₀ i₀).property.trans (e₀ j).property.symm)))
      exact e (congrArg Fin.val a₀)
  have b : size (S₀) = L := sch.length
  exact l _ (i₀.isLt.trans_eq b.symm) b.le

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
