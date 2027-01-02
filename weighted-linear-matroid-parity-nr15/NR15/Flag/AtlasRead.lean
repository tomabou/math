import NR15.Flag.Atlas

/-! Replay with an arbitrary mask of physical components. -/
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

namespace Atlas
open Vault
open Sight Course
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : Course.State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

variable (done : Course.Finished r.sound M y s (Course.count N) z ξ γ ψ)
local notation "q₁" => ((M,z) : Shelf F)

variable {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
    {T : Set H} {k : H}
    (stack : Stacked R x P)
    [Fintype U]
    (q : Calendar A τ f pay s R (evalAt N x.1.1.1.2) (piles N x) P T Q)
    (safe : Safe Q T)
    (eq : ∀ i, y 0 i = Q (R.ofAxis i))

variable {U₀ : Mem Bool} {j₂ : ℕ} {Y₁ : Grid F}
local notation "w₁" => ((((M,z),N,Level.count x,Course.count N),U₀) : Atlas.Frame F)
local notation "p₁" => ((N,Level.count x,u₁) : Echo.Params)

def chosen (ψ : BasisAt F N) (U : Mem Bool) : BasisAt F N :=
  fun i => if U i.val then ψ i else axis F i
local notation "C₁" => chosen ψ U₀

include r done
theorem value (h : j₂ < Echo.D (p₁)) (v : Needs x u₁ i) :
    Atlas.apply (w₁) u₁ Y₁ j₂ i.val = Probe.row N (Y₁ j₂) ((C₁) i) := by
  have w := Echo.response (H:=Y₁) r done.book _ h i v
  rw [Atlas.apply]
  refine (rectangle_in _ h (Sight.in_range v)).trans ?_
  change (if U₀ i.val then Echo.reply _ j₂ i.val else Y₁ j₂ i.val) = _
  rw [chosen]
  split
  · exact w
  exact (Probe.axisAt _).symm

theorem dark (v : i.val < Level.count x) (w : (C₁) i j ≠ 0) : j.val < Level.count x := by
  rw [chosen] at w
  split at w
  · have h := (done.surface.together done.secured w).1 true (.inr v)
    exact h.resolve_left (by decide : true ≠ false)
  exact (same_axis w) ▸ v

omit done in
include stack in
theorem contact (h : i.val < Level.count x) :
    raw (w₁) i.val j.val = D.B i j := by
  have a : i.val ≠ rows (w₁) := h.ne
  rw [raw,ite_eq_right a]
  change (if boss M i.val = boss M j.val then 0 else
    edgeAt (Level.count x) (Fold.Panel.contacts M) i.val j.val) = _
  rw [axis_name r,axis_name r]
  split
  next t =>
    have y : (R.hub (R.ofAxis i)).val = (R.hub (R.ofAxis j)).val :=
      (stack.root.data.hub i).symm.trans (t.trans (stack.root.data.hub j))
    exact (stack.clean i j ((R.own _).symm.trans
      ((congrArg R.ofAxis (Fin.ext y)).trans (R.own _)))).symm
  next t =>
    exact (r.full.outer i j t).trans (stack.root.data.mat _ _)

omit done in
include stack in
theorem external (i : Fin N) :
    raw (w₁) (Level.count x) i.val = D.c i := by
  rw [raw,ite_eq_left (show Level.count x = rows (w₁) from rfl)]
  change (Fold.Panel.cabinet M).1.1.1.1.2.2.2 i.val = _
  rw [r.same]
  exact stack.root.data.input i

end Atlas
end Pass
end Bottom
end NR15.Flag.Ordered
