import NR15.Flag.ParcelPort

/-! A light column and every axis carrying its support
have the same owner. This permits one transpose replay. -/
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

theorem provided (u : Bool) (N R : ℕ) : capacity (N,R,u) ≤ Echo.D (N,R,u) := by
  cases u <;> simp [Echo.D,capacity,Wave.requests] <;> omega

theorem invert (g : i.val < capacity (p₁)) : Needs x (flip (p₁)).2.2 i := by
  cases u₁
  · exact .inr g
  exact .inl rfl

theorem columns (g : j.val < Echo.W (p₁)) : j.val < Echo.D (flip (p₁)) := by
  cases u₁
  · exact g.trans_le (provided true N (Level.count x))
  exact g.trans_le (provided false N (Level.count x))

include r sch
theorem promised (v : i ∈ Light r.sound (e₀ i₀).val) (g : i.val < capacity (p₁)) :
    clock (q₂) i.val = i₀.val := by
  rw [clock,ite_eq_left (show i.val < capacity (q₂).2.1 from g)]
  exact own r sch v

theorem pulse_at (v : i ∈ Light r.sound (e₀ i₀).val) :
    pulse (q₂) k i.val = Probe.pairAt M.1 (Bottom.depth (M,(e₀ i₀).val.val)) k i.val := by
  have h : (q₂).1.2.2.1 i.val = i₀.val := own r sch v
  rw [pulse,h,place_at r sch]

include mov sec
theorem source (v : i ∈ Light r.sound (e₀ i₀).val) (g : i.val < capacity (p₁))
    (h : j.val < Echo.W (p₁)) :
    Probe.row N (probe (q₂) j.val) (ψ i) =
      Probe.row N (Probe.pairAt M.1 (Bottom.depth (M,(e₀ i₀).val.val)) j.val) (ψ i) := by
  apply Probe.restricted
  intro l f
  have a := mov.fresh sec (e₀ i₀).property v f
  have b := (mov.together sec f).1 _ (invert g)
  rw [Probe.axisAt]
  exact (rectangle_in _ (columns h) (Sight.in_range b)).trans (pulse_at r sch a)

end Parcel
end Pass
end Bottom
end NR15.Flag.Ordered
