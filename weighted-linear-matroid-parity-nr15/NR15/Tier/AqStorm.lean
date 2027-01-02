import NR15.Tier.ApStorm
import NR15.Flag.MatchingRetie
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}


def gain (κ : Replace.Packet F) (v : Fin n → F) (i : Fin n) (k : ℕ) :=
  if i = Old.pin n κ k then Old.delta n κ k ⬝ᵥ Old.basis n κ k v else 0

theorem sum_basis (v : Fin n → F) (i : Fin n) (k : ℕ) :
    Old.basis n κ k v i = v i + ∑ s ∈ range k, gain κ v i s := by
  induction k with
  | zero => rw [range_zero,sum_empty,add_zero];rfl
  | succ k ih =>
    have e : Old.basis n κ (k+1) v i = Old.basis n κ k v i + gain κ v i k :=
      Vote.file_next v i (replica n (fun _ => 0) κ) k
    rw [e,ih,sum_range_succ,add_assoc]

namespace SliceOf
variable (hSlice : SliceOf n κ η ι₀) (st₁ : Match.Straight n χ κ)
    (st₂ : Match.Straight n χ₁ η)
include hSlice st₁

theorem gain_eq (h : o < η.1) (v : Fin n → F) (i : Fin n)
    (e : ∀ j ∈ Old.area n η o, Old.basis n κ (ι₀ o) v j = Old.basis n η o v j) :
    gain κ v i (ι₀ o) = gain η v i o := by
  have b := hSlice.slot _ h
  rw [gain,gain,b.tip,← b.same]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases p : Old.delta n κ (ι₀ o) j = 0
  · rw [p,zero_mul,zero_mul]
  rw [e _ ((Set.ext_iff.mp b.zone _).mp (st₁.inside _ b.old j p))]

include st₂

theorem basis (h : o < η.1) (v : Fin n → F) (w : i ∈ Old.area n η o) :
    Old.basis n κ (ι₀ o) v i = Old.basis n η o v i := by
  induction o using Nat.strong_induction_on generalizing i with
  | h o ih =>
    rw [sum_basis,sum_basis]
    congr 1
    apply hSlice.sums h w
    · intro k c p
      rw [gain,ite_eq_right]
      rintro rfl
      exact p (st₁.pivot _ (c.trans (hSlice.slot _ h).old))
    · intro l c p
      rw [gain,ite_eq_right]
      rintro rfl
      exact p (st₂.pivot _ (c.trans h))
    intro l c _
    exact hSlice.gain_eq st₁ (c.trans h) v i (fun _ r => ih l c (c.trans h) r)

theorem basis_next (h : o < η.1) (v : Fin n → F) (w : i ∈ Old.area n η o) :
    Old.basis n κ (ι₀ o+1) v i = Old.basis n η (o+1) v i := by
  rw [sum_basis,sum_basis,sum_range_succ,sum_range_succ,← add_assoc,← add_assoc,
    ← sum_basis,← sum_basis,hSlice.basis st₁ st₂ h v w]
  exact congrArg _ (hSlice.gain_eq st₁ h v i (fun _ => hSlice.basis st₁ st₂ h v))

end SliceOf


end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
