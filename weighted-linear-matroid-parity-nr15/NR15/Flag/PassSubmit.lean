import NR15.Flag.PassProgress

/-! Advance by one actual solver output. All old entries retain
their descriptions and all earlier stages remain unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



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



abbrev Signals (F : Type) := ProbeData F × Ids × Grid F

def wireIn (M : Fold.Panel F) (slot n : ℕ) (G : Archive F) (Y : Signals F) : Demand F :=
  ((((M,slot),n,G.1.1),Y.1,G.1.2),Y.2)

structure Offers (b₀ : Level.Sound N x) (M : Fold.Panel F)
    (a : Fold.Slot x) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (Y : Signals F) : Prop where
  core : Probed b₀ a n ξ γ ψ M Y.1
  layout : Pale.Layout b₀ a Y.2.1
  extra : prePale b₀ a n ξ γ ψ M Y.2.1 Y.2.2

variable {δ : ℝ} {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    (positive : 0 < δ)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (z₁ : Schedule r.sound M ℓ e₀)
    (w : Running r.sound M e₀ y s n G ξ γ ψ i₀.val)
    {Y : Signals F}
    (q₁ : Offers r.sound M (e₀ i₀).val (address N n i₀.val) ξ γ ψ Y)

include r light ok calendar grows positive z₁ w q₁
theorem submit :
    ∃ o ξ' γ',
      Submit J δ (wireIn M (e₀ i₀).val.val (address N n i₀.val) G Y)
        o (slotCost δ r.sound (e₀ i₀).val) ∧
      Running r.sound M e₀ y s n (push G (e₀ i₀).val.val i₀.val o) ξ' γ' ψ (i₀.val+1) ∧
      Extends e₀ i₀.val G ξ γ (push G (e₀ i₀).val.val i₀.val o) ξ' γ' := by
  have u := w.room.trans (Nat.le_add_right n ((4*N+4)*i₀.val))
  have h a m := w.ready a (earlier_child z₁ (i₀:=i₀) m)
  obtain ⟨o,d,P,θ,v,b⟩ := solve_slot r light w.leaves u h (w.front i₀)
    q₁.core ok q₁.layout q₁.extra calendar grows positive
  obtain ⟨ψ,σ,l⟩ := derive b.frame
  exact ⟨o,_,_,v,progress z₁ w b l,written rfl⟩

end Pass
end Bottom
end NR15.Flag.Ordered
