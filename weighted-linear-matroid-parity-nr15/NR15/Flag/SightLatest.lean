import NR15.Flag.SightOrder

/-! The last writer of a physical coordinate is a terminal
slot. Later pivots lie outside its entire physical support. -/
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


def Latest (e : Fin L ≃ Bucket b₀ ℓ) (j : Fin L) (i : Fin N) :=
  i ∈ Body b₀ (e j).val ∧ ∀ k : Fin L, j.val < k.val → i ∉ Body b₀ (e k).val

theorem latest (h : ∃ j, i ∈ Body b₀ (e j).val) : ∃ j, Latest e j i := by
  let V := univ.filter (fun j => i ∈ Body b₀ (e j).val)
  have m : V.Nonempty := by
    obtain ⟨j,g⟩ := h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  obtain ⟨j,w,g⟩ := exists_max_image V Fin.val m
  exact ⟨j,(mem_filter.mp w).2,fun k h v =>
    h.not_ge (g k (mem_filter.mpr ⟨mem_univ _,v⟩))⟩

variable (q : Latest e i₀ i)
include z₀ q

theorem Latest.terminal : Terminal b₀ (e i₀).val := by
  intro r h
  have u : lev b₀ r = ℓ := h.2.trans (e i₀).property
  obtain ⟨k,w⟩ := e.surjective ⟨r,u⟩
  have p : (e k).val = r := congrArg Subtype.val w
  subst r
  exact q.2 k (by rw [z₀.prior _ _ h];omega) (h.1.sub q.1)

theorem Latest.free (h : i₀.val < j₁.val) :
    Disjoint (Body b₀ (e i₀).val) (Body b₀ (e j₁).val) := by
  apply disjoint_left.mpr
  intro k u v
  exact q.2 j₁ h (contained v u (ahead z₀ u v h).le q.1)

theorem Latest.outer {C : Fin N → F} (sup : ∀ j, C j ≠ 0 → j ∈ Body b₀ (e i₀).val)
    (w : Erasing e φ L) : φ (i₀.val+1) C = φ L C := by
  have g (k : ℕ) (l : i₀.val+1 ≤ k) (m : k ≤ L) : φ k C = φ L C := by
    induction m using Nat.decreasingInduction with
    | self => rfl
    | of_succ k t ih =>
      let j : Fin L := ⟨k,t⟩
      have v : C (hub b₀ (e j).val) = 0 := by
        by_contra p
        exact disjoint_left.mp (q.free z₀ (j₁:=j) l) (sup _ p) (Fold.home _ _)
      change φ j.val C = _
      rw [w j t,Direct.intact v]
      exact ih (by omega)
  exact g _ le_rfl i₀.isLt

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
