import NR15.Flag.PassReady

/-! One replay transition, preserving every value needed at
a strictly later stage. -/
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

variable (start : Ready e n ξ γ ψ u₁ φ t₀ Y)
    (blank : Patches N n G u₁ φ t₀ j₀ Y)
    (er : Erasing e φ j₀)
    (b : j₀ ≤ t) (v₀ : t₀ < j₀)
local notation "out" => Script.change (actions G u₁ t₀) Y


include run b v₀
theorem after (j : ℕ) (u : address N n (t₀+1) ≤ j) : (out) j = Y j := by
  have h := v₀.trans_le (b.trans run.segment)
  obtain ⟨_,d,P,θ,Z,m,_⟩ := run.past ⟨t₀,h⟩ (v₀.trans_le b)
  rw [address_step,advance] at u
  have v : ¬Script.marked (action (G.2 t₀) u₁) j :=
    fun q => (show address N n t₀+N ≤ j by omega).not_gt ((m.flow u₁).after _ q).2
  exact m.quiet u₁ Y _ v (.inr (by change address N n t₀ + 2*N ≤ j;omega))

include blank in
theorem after_patches : Patches N n G u₁ φ (t₀+1) j₀ (out) := by
  intro i h m w j l
  rw [after run b v₀ _ ((address_mono h).trans (by omega))]
  exact blank _ (Nat.le_of_succ_le h) m w j l

include start in
theorem after_seed (i : Fin L) (v : t₀+1 ≤ i.val) :
    Seed b₀ (e i).val (address N n i.val) ψ u₁ (φ i.val) (out) := by
  have g := start.future i (Nat.le_of_succ_le v)
  have h := address_mono (n:=n) (N:=N) v
  refine ⟨?_,?_⟩
  · intro j m u
    rw [after run b v₀ _ (h.trans (Nat.le_add_right _ _))]
    exact g.light j m u
  intro q t u
  rw [after run b v₀ _ (h.trans (Nat.le_add_right _ _))]
  exact g.hub q t u

include z₀ start blank er
theorem forward :
    Script.Maps (actions G u₁ t₀) Y (out) ∧ Ready e n ξ γ ψ u₁ φ (t₀+1) (out) := by
  let i : Fin L := ⟨t₀,v₀.trans_le (b.trans run.segment)⟩
  obtain ⟨_,d,P,θ,Z,h,f⟩ := run.past i (v₀.trans_le b)
  have q := read_current z₀ start (i₀:=i) rfl
  rw [er i v₀] at q
  obtain ⟨a,l⟩ := h.apply u₁ (φ (t₀+1)) Y q (blank _ le_rfl v₀)
  refine ⟨a,after_seed run start b v₀,?_⟩
  intro j m y
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ m) with e₁|p
  · rw [show j = i from Fin.ext e₁]
    exact reports h f l
  have g := y.resolve_left (by omega)
  intro k w
  rw [quiet z₀ run g w Y t₀ (v₀.trans_le b) p]
  exact start.past j p (.inr g) k w

end Pass
end Bottom
end NR15.Flag.Ordered
