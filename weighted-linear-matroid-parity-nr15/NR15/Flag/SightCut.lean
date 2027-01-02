import NR15.Flag.SightRows

/-! The same recursive replay seeds all input columns and
all unchanged output columns. -/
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

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {B : Wave.Bank F} {H : Grid F} {k : ℕ}


local notation "Φ" => shadows M ℓ N B H
variable (h : Matches x M ℓ u₁ B H N) (small : k < B.1)
    (mov : Moving r.sound ℓ ξ ψ) (sec : Secured r.sound ℓ ξ)

def cut (B : Wave.Bank F) (d : ℕ) :=
  rectangle B.1 d (fun j => Patch.peek B.2 j 0)

def Evaluates (x : Cabinet F) (ψ : BasisAt F N) (u : Bool)
    (D : ℕ) (Y Z : Grid F) :=
  ∀ k < D, ∀ i : Fin N, Needs x u i → Z k i.val = Probe.row N (Y k) (ψ i)

theorem in_range (b : Needs x u₁ i) : i.val < dim N (Level.count x) u₁ := by
  cases u₁
  · exact i.isLt
  exact b.resolve_left (by decide : true ≠ false)

include h small mov sec
theorem earlier (u : Needs x u₁ i) :
    Probe.row N (cut B (dim N (Level.count x) u₁) k) (ψ i) = (Φ) k 0 (ψ i) := by
  apply Probe.restricted
  intro j g
  have b := (mov.together sec g).1 u₁ u
  rw [cut,rectangle_in _ small (in_range b)]
  exact h.read_at small b 0

include r sch
theorem arrival (v₀ : i ∈ Light r.sound (e₀ i₀).val) :
    (Φ) k 0 (ψ i) = (Φ) k i₀.val (ψ i) := by
  apply Probe.restricted
  intro j g
  have b := mov.fresh sec (e₀ i₀).property v₀ g
  have f : future (tape (M,ℓ)) 0 j.val = future (tape (M,ℓ)) i₀.val j.val := by
    apply no_visit (z:=tape (M,ℓ)) (i₀.isLt.le.trans_eq sch.length.symm)
    intro l t
    let k₀ : Fin L := ⟨l,t.trans i₀.isLt⟩
    have d : j ∉ Body r.sound (e₀ k₀).val := unseen sch b t
    rw [show (tape (M,ℓ)).2 l = _ from tape_axis r sch k₀]
    exact fun w => d (Fin.ext w ▸ home r.sound (e₀ k₀).val)
  rw [shadows,curve,Probe.axisAt,read,read,f]

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
