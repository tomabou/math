import NR15.Tier.AoStorm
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


structure Comparable (n : ℕ) [NeZero n] (κ η : Replace.Packet F) (ι₀ : ℕ → ℕ)
    (χ χ₁ : Fin n → Bool) (π : Fin n → ℤ) : Prop extends SliceOf n κ η ι₀ where
  first : Match.Straight n χ κ
  second : Match.Straight n χ₁ η
  law₁ : ∀ k < κ.1, Laurel.Law n (replica n π κ) k
  law₂ : ∀ k < η.1, Laurel.Law n (replica n π η) k
  time : ∀ k < η.1, Height.lengthAt (orderTag n κ) (ι₀ k) = Height.lengthAt (orderTag n η) k

namespace Comparable

variable (cp : Comparable n κ η ι₀ χ χ₁ π)
include cp

theorem price (h : o < η.1) (w : i ∈ Old.area n η o) :
    (replica n π κ).price n (ι₀ o) i = (replica n π η).price n o i := by
  rw [Matching.tally,Matching.tally]
  congr 1
  apply cp.toSliceOf.sums h w
  · intro k _ u
    rw [Matching.inc,ite_eq_right u]
  · intro k _ u
    rw [Matching.inc,ite_eq_right u]
  intro l e u
  have b := e.trans h
  have q := cp.slot l b
  have t : (κ.2.1.2 (ι₀ l)).2.2.2.1 = (η.2.1.2 l).2.2.2.1 := cp.time l b
  rw [Matching.inc,Matching.inc,q.zone,cp.first.addr _ q.old,cp.second.addr _ b,q.tip,t]

theorem base (h : o < η.1) :
    Height.beginAt (orderTag n κ) (ι₀ o) = Height.beginAt (orderTag n η) o := by
  have q := cp.slot _ h
  refine (cp.law₁ _ q.old).base.symm.trans (Eq.trans ?_ (cp.law₂ _ h).base)
  change (replica n π κ).price n (ι₀ o) (Old.pin n κ (ι₀ o)) = _
  rw [q.tip]
  exact cp.price h (cp.second.pivot o h)

theorem invoice (u : Tidy.Invoice n κ ν W) : Tidy.Invoice n η ν W :=
  cp.toSliceOf.ticket cp.time (fun _ => cp.base) u

theorem price_next (h : o < η.1) (w : i ∈ Old.area n η o) :
    (replica n π κ).price n (ι₀ o + 1) i = (replica n π η).price n (o+1) i := by
  have q := cp.slot o h
  have t : (κ.2.1.2 (ι₀ o)).2.2.2.1 = (η.2.1.2 o).2.2.2.1 := cp.time o h
  rw [Matching.tally,Matching.tally,sum_range_succ,sum_range_succ,← add_assoc,← add_assoc,
    ← Matching.tally,← Matching.tally,cp.price h w]
  rw [Matching.inc,Matching.inc,q.zone,cp.first.addr _ q.old,cp.second.addr _ h,q.tip,t]

end Comparable


end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
