import NR15.Flag.Vault

/-! Geometry of the root pass: every wide component has one
directory slot starting exactly at zero. A binary component
contains no directory slots at any depth. -/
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

namespace Vault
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

def Wide (x : Cabinet F) (j : Fin N) :=
  IndexStack.wide j (Level.cell x 0 j)

theorem root (h : Wide x j) (b₀ : Level.Sound N x) :
    ∃ a, hub b₀ a = j ∧ top a = 0 := by
  obtain ⟨a,⟨v,p,_⟩,_⟩ := Fold.unique b₀ h
  exact ⟨a,v,Nat.eq_zero_of_le_zero p⟩

theorem below (v : i ∈ Level.cell x 0 j) (h : i ∈ Body b₀ a) :
    Wide x j :=
  lift_wide (Fold.wide le_rfl (Fold.depth b₀ a)) (in_body.mp (home b₀ a))
    (within b₀ v (in_body.mp h) (Nat.zero_le _)) j

theorem unvisited (v : i ∈ Level.cell x 0 j) (h : ¬ Wide x j) :
    ∀ a, i ∉ Body b₀ a := fun _ q => h (below v q)

include r
theorem axis_name (i : Fin N) : boss M i.val = Level.label x i.val 0 := by
  rw [boss,r.same]
  rfl

theorem raw_wage (i : Fin N) : amount M i.val = x.1.1.1.2 i.val := by
  rw [amount,r.same]
  rfl

theorem length : cap (q₁) = (Level.directory x).1 :=
  congrArg Prod.fst r.valid.dir

theorem top_at (a : Fold.Slot x) : firstAt (Vault.dir (q₁)) a.val = top a := by
  change firstAt (Fold.Panel.directory M).1 a.val = _
  rw [r.valid.dir]
  rfl

include done
theorem from_wide (g : top a = 0) (v : i ∈ Body r.sound a) :
    ψ i = ξ a i :=
  done.surface.atTop i a (Nat.lt_succ_of_le (lev_le _ _)) v
    (fun _ _ _ => g.trans_le (Nat.zero_le _))

theorem from_small (v : i ∈ Level.cell x 0 j) (h : ¬ Wide x j) :
    ψ i = axis F i :=
  done.surface.idle _ (fun ⟨_,_,m⟩ => unvisited v h _ m)

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
