import NR15.Flag.SightTrayLater

/-! The seeded value is read either from the recursive result
on the first light occurrence or from the raw physical hub. -/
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

variable {B : Wave.Bank F} {H : Grid F} {k : ℕ}


local notation "Φ" => shadows M ℓ N B H
variable (h : Matches x M ℓ u₁ B H N) (small : k < B.1)
    (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound ℓ ξ)

variable {V : Grid F}
local notation "a₂" => tray M ℓ u₁ N n B V
open NR15.Root

local notation "wiring" => (address N n i₀.val + i.val)

theorem pour_on (a : Tray F) {l : ℕ} (p : l < (coming a t).1) :
    pour a k t Y (base a t + (coming a t).2 l) = a.2.2.2 k ((coming a t).2 l) :=
  scatter_on (dest:=fun j => base a t + (coming a t).2 j)
    (f:=fun j => a.2.2.2 k ((coming a t).2 j)) p
    (fun _ _ w => congrArg (a.2.2.2 k) (Nat.add_left_cancel w).symm)

theorem pour_hub (a : Tray F) (p : ∀ l < (coming a t).1, spare a t ≠ (coming a t).2 l) :
    pour a k t Y (base a t + spare a t) = Patch.peek a.2.2.1.2 k t (spare a t) := by
  rw [pour]
  rw [scatter_off (fun l m v => p l m (Nat.add_left_cancel v)),Sight.insert]
  exact store_same _ _ _

include r sch small
theorem from_light (v₀ : i ∈ Light r.sound (e₀ i₀).val) (v₁ : Needs x u₁ i) :
    prefill (a₂) k (wiring) = V k i.val := by
  have l : i ∈ shade x (Light r.sound (e₀ i₀).val) u₁ := by
    cases u₁
    · exact v₀
    exact mem_filter.mpr ⟨v₀,v₁.resolve_left (by decide : true ≠ false)⟩
  obtain ⟨j,b,w⟩ := DNS.Stack.Lists.exists (listed (u₁:=u₁) r sch i₀) (mem_image_of_mem _ l)
  rw [retained r sch small,nextAt,← w]
  exact pour_on (a₂) b

theorem from_hub (v₀ : Heavy r.sound (e₀ i₀).val a) :
    prefill (a₂) k (address N n i₀.val + (hub r.sound a).val) =
      Patch.peek B.2 k i₀.val (hub r.sound a).val := by
  obtain ⟨j,g,rfl⟩ := heavy_time sch v₀
  have q : spare (a₂) i₀.val = (hub r.sound (e₀ j).val).val := by
    change rawPivot (M,ℓ) (i₀.val-1) = _
    rw [← g,Nat.add_sub_cancel,index r sch]
  rw [retained r sch small,nextAt,← q]
  refine pour_hub (a₂) (t:=i₀.val) ?_
  intro l p f
  obtain ⟨i,h,t⟩ := mem_image.mp (DNS.Stack.Lists.get (listed (u₁:=u₁) r sch i₀) p)
  have w : i ∈ Light r.sound (e₀ i₀).val := by
    cases u₁
    · exact h
    exact (mem_filter.mp h).1
  have c : hub r.sound (e₀ j).val = i := Fin.ext (q.symm.trans (f.trans t.symm))
  exact (mem_filter.mp w).2 _ v₀ (c ▸ home r.sound _)

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
