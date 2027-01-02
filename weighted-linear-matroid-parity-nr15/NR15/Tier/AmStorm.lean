import NR15.Tier.AlStorm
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


structure SliceOf (n : ℕ) [NeZero n] (κ η : Replace.Packet F) (ι₀ : ℕ → ℕ) : Prop where
  pin : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k
  slot : ∀ o < η.1, Mount n κ η (ι₀ o) o

namespace SliceOf
variable (hSlice : SliceOf n κ η ι₀)
include hSlice

theorem inj : Set.InjOn ι₀ ↑(range η.1) := by
  intro k h o u e
  have x := hSlice.slot k (mem_range.mp h)
  have y := hSlice.slot o (mem_range.mp u)
  rw [← e] at y
  have p := hSlice.pin _ x.old
  exact le_antisymm (le_of_not_gt (fun e => lt_irrefl _ ((Matching.earlier y x p p).mpr e)))
    (le_of_not_gt (fun e => lt_irrefl _ ((Matching.earlier x y p p).mpr e)))

theorem edge (h : k < η.1) (v : Edge (orderTag n η) k o) :
    Edge (orderTag n κ) (ι₀ k) (ι₀ o) := by
  obtain ⟨i,p,u,b,q,g⟩ := v
  have x := hSlice.slot k h
  have y := hSlice.slot o b
  have c : i ∈ Old.area n κ (ι₀ k) := (Set.ext_iff.mp x.zone _).mpr p
  have d : i ∈ Old.area n κ (ι₀ o) := (Set.ext_iff.mp y.zone _).mpr q
  refine ⟨i,c,(Matching.earlier x y c d).mpr u,y.old,d,?_⟩
  have len : ∀ l, k+1 ≤ l → l ≤ o → Glass.depth η i.val l = mountSlot η i k := by
    intro l e
    induction l, e using Nat.le_induction with
    | base =>
      intro _
      rw [Glass.depth_succ,ite_eq_left (show Glass.has η i.val k = true from p)]
      rfl
    | succ l e ih =>
      intro m
      rw [Glass.depth_succ,ite_eq_right (show Glass.has η i.val l ≠ true from g _ e m),
        add_zero,ih (Nat.le_of_succ_le m)]
  intro l e m r
  have r' := Charted.strict e (i:=i) c
  have s := Charted.strict m (i:=i) (show i ∈ Old.area n κ l from r)
  rw [x.rank _ c] at r'
  rw [y.rank _ d,show mountSlot η i o = mountSlot η i k + 1 from congrArg (· + 1) (len o u le_rfl)] at s
  omega

end SliceOf

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
