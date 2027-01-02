import NR15.Flag.ParcelPrimary

/-! The mask reaches the requested functional at the
specified time, for all ordinary probes of the level. -/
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
local notation "p₁" => ((N,Level.count x,u₁) : Params)
local notation "q₂" => setup M ℓ N (Level.count x) u₁ P
local notation "b₂" => output (q₂)
variable {k : ℕ}


variable (old : Echo.Stored r.sound M y s ℓ P ψ)
    (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound ℓ ξ)

local notation "Φ₂" => shadows M ℓ N (b₂) (intended (q₂) ψ)

include r sch

theorem wanted {b : Dual F (Fin N → F)} (v : k < D (p₁)) (g : clock (q₂) k = i₀.val)
    (u : ∀ j : Fin N, intended (q₂) ψ k j.val = b (axis F j)) :
    Wave.Wants (b₂) (Φ₂) i₀.val k b := by
  have w : Wave.due (b₂) k = i₀.val := by
    rw [targets v,g,min_eq_right (show i₀.val ≤ size (S₀) from i₀.isLt.le.trans_eq sch.length.symm)]
  refine ⟨v,w,?_⟩
  rw [← w]
  have l := accepts (M:=M) (ℓ:=ℓ) (N:=N) (P:=P) (x:=x) (u₁:=u₁) (ψ:=ψ)
  rw [l.done v]
  exact LinearMap.ext (fun _ => Probe.restricted (fun j _ => u j))

include old mov sec in
theorem wanted_pair (v : i ∈ Light r.sound (e₀ i₀).val) (g : i.val < capacity (p₁)) :
    Wave.Wants (b₂) (Φ₂) i₀.val i.val (pairProbe (M,(e₀ i₀).val.val) (ψ i)) := by
  apply wanted r sch (g.trans_le (provided _ _ _)) (promised r sch v g)
  intro j
  rw [pairProbe,Probe.axisAt]
  exact primary r sch old mov sec v g

theorem wanted_trial (f₁ : u₁ = false) (i₀ : Fin L) :
    Wave.Wants (b₂) (Φ₂) i₀.val (Level.count x+i₀.val)
      (trialProbe N (M,(e₀ i₀).val.val)) := by
  have g : capacity (p₁) ≤ Level.count x+i₀.val := by
    subst u₁
    exact Nat.le_add_right _ _
  have v : Level.count x+i₀.val < D (p₁) := by
    subst u₁
    exact Nat.add_lt_add_left (i₀.isLt.trans_le (length_cap e₀)) _
  have a : clock (q₂) (Level.count x+i₀.val) = i₀.val := by
    rw [clock,ite_eq_right (show ¬ Level.count x+i₀.val < capacity (q₂).2.1 from g.not_gt)]
    subst u₁
    exact Nat.add_sub_cancel_left _ _
  apply wanted r sch v a
  intro j
  rw [secondary_read g v,trialProbe,Probe.axisAt,secondary,a,place_at r sch]
  subst u₁
  rfl

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
