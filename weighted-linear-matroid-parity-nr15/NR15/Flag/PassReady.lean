import NR15.Flag.PassQuiet

/-! A functional that has reached a cut of the chronological
schedule has only two obligations. It has to remember earlier
terminal arms and the immediate predecessor, and preserve all
fresh inputs lying ahead. -/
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


def Erasing (e : Fin L ≃ Fold.Bucket b₀ ℓ) (φ : ℕ → Dual F (Fin N → F)) (b : ℕ) :=
  ∀ i : Fin L, i.val < b →
    φ i.val = Direct.erase (hub b₀ (e i).val) (φ (i.val+1))

structure Seed (b₀ : Level.Sound N x) (a : Fold.Slot x) (n : ℕ) (ψ : BasisAt F N)
    (u : Bool) (φ : Dual F (Fin N → F)) (Y : Mem F) : Prop where
  light : ∀ i ∈ Light b₀ a, Needs x u i → Y (n+i.val) = φ (ψ i)
  hub : ∀ q, Heavy b₀ a q → Needs x u (Fold.hub b₀ q) →
    Y (n+(Fold.hub b₀ q).val) = φ (axis F (Fold.hub b₀ q))

structure Ready (e : Fin L ≃ Fold.Bucket b₀ ℓ) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (u : Bool) (φ : ℕ → Dual F (Fin N → F)) (b : ℕ) (Y : Mem F) : Prop where
  future : ∀ i : Fin L, b ≤ i.val →
    Seed b₀ (e i).val (address N n i.val) ψ u (φ i.val) Y
  past : ∀ i : Fin L, i.val < b → i.val + 1 = b ∨ Terminal b₀ (e i).val →
    Reports b₀ (e i).val ξ γ u (φ (i.val+1)) Y

def Patches (N n : ℕ) (G : Archive F)
    (u : Bool) (φ : ℕ → Dual F (Fin N → F)) (a b : ℕ) (Y : Mem F) :=
  ∀ i, a ≤ i → i < b →
    patched (suffix (G.2 i)) N (address N n i) u (φ (i+1)) Y

variable (start : Ready e n ξ γ ψ u₁ φ t₀ Y)

include z₀ start in
theorem read_current (w : i₀.val = t₀) :
    Reads b₀ (e i₀).val (address N n i₀.val) ξ γ ψ u₁ (φ i₀.val) Y := by
  have y := start.future i₀ w.ge
  refine ⟨y.light,y.hub,?_⟩
  intro a h i m l v
  obtain ⟨j,e,rfl⟩ := heavy_time z₀ h
  have q := start.past j (by omega) (.inl (e.trans w)) i ⟨m,l,v⟩
  rw [e] at q
  exact q

include start ext in
theorem transfer (w : t₀ ≤ t) : Ready e n ξ' γ' ψ u₁ φ t₀ Y := by
  refine ⟨start.future,?_⟩
  intro i l v
  obtain ⟨_,r,m⟩ := ext.prior _ (.inr ⟨i,l.trans_le w,rfl⟩)
  intro j z
  rw [← r,← m]
  exact start.past i l v j z

end Pass
end Bottom
end NR15.Flag.Ordered
