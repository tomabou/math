import NR15.Flag.EchoUp

/-! Every replay on the saved tape respects a fixed budget
that depends only on dimensions and color. -/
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

namespace Echo
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
    {δ : ℝ} (pos : 0 < δ) {H V : Grid F} {k : ℕ}
local notation "p₁" => ((N,Level.count x,u₁) : Params)
local notation "a₁₀" => (((p₁),(M,ℓ),H) : Input F)
local notation "a₁₁" => (((a₁₀),(n,G),V) : Back F)
local notation "b₂" => bank (a₁₀)

theorem one (k : ℕ) : Set.InjOn (Palette.series k).2 (range k) :=
  NR15.Root.DNS.Stack.Lists.inj (Palette.listed_series k)

theorem self {k j : ℕ} (p : j < k) : (Palette.series k).2 j = j := tab_in 0 id p

include r sch p pos
theorem fits_request :
    Patch.service δ (request (a₁₁)) (Patch.invoke (request (a₁₁))) (cost δ (p₁)) := by
  have b : size (M,ℓ) = L := sch.length
  have w : 0+size (M,ℓ) ≤ L := by omega
  have v := Patch.fit (I:=Palette.series (D (p₁))) (V:=prefill (Echo.tray (a₁₁)))
    (u₁:=u₁) (m₀:=(b₂).2) sch p w (one _)
  refine ⟨rfl,_,_,v,le_trans ?_ (cover pos (p₁)).2.2⟩
  change Patch.fee δ _ _ (D (p₁)) (size (M,ℓ)) ≤ _
  have h : size (M,ℓ) ≤ quota (Level.count x) := b.trans_le (length_cap e₀)
  unfold Patch.fee Script.bill
  have t : 0 ≤ Script.fee δ (allowance N (Level.count x) u₁) (quota (Level.count x)) :=
    zero_le_one.trans (Script.amount pos)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr h)) le_rfl) (by positivity)

theorem fits : Fits δ (a₁₁) (cost δ (p₁)) := by
  have c : size (M,ℓ) ≤ quota (Level.count x) := sch.length.trans_le (length_cap e₀)
  obtain ⟨y,b,_⟩ := cover pos (p₁)
  refine ⟨?_,?_,b,size_le pos c,(charge ?_).trans b,fits_request r sch p pos⟩
  · change (size (M,ℓ):ℝ)*((N:ℝ)+1) ≤ _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr c).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)).trans y
  · intro j h
    exact card_size r sch p ⟨j,h.trans_eq sch.length⟩
  exact (tray_cap (u₁:=u₁) (n:=n) (B:=(b₂)) (V:=V) r sch).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (length_cap e₀) _) _)

end Echo
end Pass
end Bottom
end NR15.Flag.Ordered
