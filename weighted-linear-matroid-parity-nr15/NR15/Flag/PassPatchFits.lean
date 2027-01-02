import NR15.Flag.PassPatchFill
import NR15.Flag.PassPatchBill

/-! Verify the actual preparation cost by the already charged
number of white additions and operations. -/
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

variable (raw : Physical m₀ row₀ N φ)
    (stop : t₀ + j₀ ≤ t)
local notation "c₀" => scene N n t₀ j₀ u₁ G


variable {I : Ids} {V : Grid F}
local notation "req" => ((((c₀),m₀),I,V) : Request F)

include run stop
theorem count_step (j : ℕ) (p : j < j₀) :
    length (c₀) (t₀+j) + 1 ≤ outlay e u₁ (t₀+j) := by
  have y : t₀+j < t := by omega
  let i : Fin L := ⟨t₀+j,y.trans_le run.segment⟩
  obtain ⟨_,d,P,θ,Z,h,_⟩ := run.past i y
  have q : 1 ≤ spending b₀ (e i).val u₁ :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [outlay,dite_eq_left i.isLt,budgetAt,Nat.add_comm]
  refine Nat.add_le_add q ?_
  unfold length
  change (if u₁ then 0 else (suffix (G.2 i.val)).1) ≤ _
  split
  · exact le_rfl
  exact h.width

theorem full_cost : cost (c₀) ≤ allowance N (Level.count x) u₁ := by
  have g := Pipe.partial_sum (X:=collect (c₀)) (a:=t₀) (n:=t)
    (w:=outlay e u₁) (Z:=inputs e n u₁) stop
  exact (sum_le_sum (fun i h => count_step (u₁:=u₁) run stop i (mem_range.mp h))).trans
    (g.trans (affordable e u₁ n run.segment))

include z₀ in
theorem fit (p : Set.InjOn I.2 (range I.1)) :
    Fits (req) (allowance N (Level.count x) u₁) (quota (Level.count x)) :=
  ⟨compact z₀ run stop (fun _ z => interval (c:=(c₀)) z),p,
    (Nat.le_add_left j₀ t₀).trans (stop.trans (run.segment.trans (length_cap e))),
    full_cost run stop⟩

end Patch
end Pass
end Bottom
end NR15.Flag.Ordered
