import NR15.Flag.PassPatch

/-! Correctness of the preparation scan. The reserved white
patch addresses are disjoint from every fresh light input and
all earlier packet positions. -/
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

namespace Patch
variable {c : Scene F} {m₀ : Mask F} {row₀ k : ℕ}


def scene (N n a b : ℕ) (u : Bool) (G : Archive F) : Scene F :=
  (((N,n),a,b),u,G)

def Physical (m₀ : Mask F) (row₀ : ℕ) (N : ℕ) (φ : ℕ → Dual F (Fin N → F)) :=
  ∀ t, ∀ i : Fin N, peek m₀ row₀ t i.val = φ t (axis F i)

variable (raw : Physical m₀ row₀ N φ)
    (stop : t₀ + j₀ ≤ t)
local notation "c₀" => scene N n t₀ j₀ u₁ G

include run
theorem extent (l : k < t) :
    length (c₀) k ≤ 2*N := by
  obtain ⟨_,d,P,θ,Z,h,_⟩ := run.past ⟨k,l.trans_le run.segment⟩ l
  have b := h.width.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (Light b₀ (e ⟨k,l.trans_le run.segment⟩).val) :
      #(Light b₀ (e ⟨k,l.trans_le run.segment⟩).val) ≤ N))
  unfold length; split
  · exact Nat.zero_le _
  exact b

theorem limit (l : k < t) :
    atTime (c₀) k + length (c₀) k ≤ address N n (k+1) := by
  rw [address_step]
  exact (Nat.add_le_add_left (extent (t₀:=t₀) (j₀:=j₀) (u₁:=u₁) run l) _).trans
    (show address N n k + 2*N+2*N ≤ advance N (address N n k) by unfold advance; omega)

include raw in
theorem produces (l : k < t) : patched (suffix (G.2 k)) N (address N n k) u₁
    (φ (k+1)) (place (c₀) m₀ row₀ k Y) := by
  intro w i p
  subst u₁
  obtain ⟨_,d,P,θ,Z,h,_⟩ := run.past ⟨k,l.trans_le run.segment⟩ l
  obtain ⟨⟨a,_,v⟩,⟨b,_,y⟩⟩ := h.extra i p
  apply (read (c:=scene N n t₀ j₀ false G) (j:=k) (i:=i) p).trans
  apply Pale.Batch.exact_value
  · change ((blocks (scene N n t₀ j₀ false G) k).2 i).2.1 = a.val at v
    rw [v,Pale.Batch.axis]
    exact raw _ _
  change ((blocks (scene N n t₀ j₀ false G) k).2 i).2.2 = b.val at y
  rw [y,Pale.Batch.axis]
  exact raw _ _

end Patch
end Pass
end Bottom
end NR15.Flag.Ordered
