import NR15.Flag.EchoServed

/-! Correctness of a complete downward and upward replay
around a previously solved level. -/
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

local notation "Φ" => shadows M ℓ N (b₂) H
variable (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound (ℓ+1) ξ)
    (eval : Evaluates x ψ u₁ (D (N,Level.count x,u₁))
      (down ((N,Level.count x,u₁),(M,ℓ),H)) V)

include r sch p mov sec eval
theorem evaluated :
    Evaluates x (rise e₀ ψ ξ) u₁ (D (p₁)) H (up (a₁₁)) := by
  intro k e i u
  have a := served r sch p mov sec eval e
  have b := all_erased (H:=H) r sch e
  have l : size (M,ℓ) = L := sch.length
  rw [Nat.zero_add,l] at b
  have w : (Φ) k L = Probe.row N (H k) := by
    rw [← l]
    exact (agrees (x:=x) (M:=M) (ℓ:=ℓ) (N:=N) (u₁:=u₁) (H:=H)).done e
  have g := combine_ok r sch p mov sec b a u
  rw [w,Probe.axisAt] at g
  have v := Sight.earlier r (agrees (x:=x) (M:=M) (ℓ:=ℓ) (N:=N) (u₁:=u₁) (H:=H)) e
    mov (fun a h => sec a (h.trans (Nat.lt_succ_self _))) u
  have t := (eval k e i u).trans v
  rw [← t] at g
  rw [up]
  apply Eq.trans (rectangle_in _ e (in_range u))
  exact g

end Echo
end Pass
end Bottom
end NR15.Flag.Ordered
