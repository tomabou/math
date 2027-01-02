import NR15.Flag.PassAllowance

/-! The ordinal of an occupied physical position determines a
unique public address and the value on every probe. -/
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

variable (h : Solved b₀ a y s n W Z ξ γ ψ o₁ d P₀ θ)
    (f : Describes (hub b₀ a) d θ o₁.1.1 (ξ a) (γ a))
    {φ : Dual F (Fin N → F)} {Y : Mem F}



def Arm (b₀ : Level.Sound N x) (a : Fold.Slot x) (i : Fin N) (u : Bool) :=
  i ∈ Body b₀ a ∧ i ≠ hub b₀ a ∧ Needs x u i
def Reports (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N)
    (u : Bool) (φ : Dual F (Fin N → F)) (Y : Mem F) :=
  ∀ i, Arm b₀ a i u → Y (γ a i) = φ (ξ a i)

include h
theorem occupied (w : i ∈ Body b₀ a) (v : i ≠ hub b₀ a) :
    ∃ j, θ (some j) = i := by
  obtain ⟨_|j,e⟩ := exact_space (fun j => in_body.mpr (h.frame.pos.inside j))
    h.frame.pos.inj h.size w
  · exact (v (e.symm.trans h.frame.pos.pivot)).elim
  exact ⟨j,e⟩

include f

theorem in_packet (g : Arm b₀ a i u₁) :
    ∃ j : Fin d.n, Bundle.wanted o₁.1.1.1 u₁ j.val ∧
      γ a i = Bundle.name o₁.1.1.1 j.val ∧ ξ a i = d.column j := by
  obtain ⟨j,p⟩ := occupied h g.1 g.2.1
  have b := (h.frame.stores.color j).symm.trans (h.frame.pos.color j)
  rw [p] at b
  have e : Bundle.wanted o₁.1.1.1 u₁ j.val := by
    rcases g.2.2 with v|v
    · exact .inl v
    right
    cases t : Bundle.black o₁.1.1.1 j.val <;> simp [t,TF.tone,v] at b ⊢
  exact ⟨j,e,p ▸ f.2 j,p ▸ f.1 (some j)⟩

theorem retained_bound (g : Arm b₀ a i u₁) : γ a i < advance N n := by
  obtain ⟨j,_,b,_⟩ := in_packet h f g
  exact b.trans_lt (h.frame.stores.bound j)

theorem reports (g : Bundle.Shows d o₁.1.1.1 φ u₁ Y) :
    Reports b₀ a ξ γ u₁ φ Y := by
  intro i l
  obtain ⟨j,m,b,p⟩ := in_packet h f l
  rw [b,p]
  exact g j m

end Pass
end Bottom
end NR15.Flag.Ordered
