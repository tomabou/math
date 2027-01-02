import NR15.Tier.AnStorm
import NR15.Flag.MatchingRetie
import NR15.Tier.WxState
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

namespace SliceOf
variable (hSlice : SliceOf n κ η ι₀)
include hSlice

theorem before (h : o < η.1) (m : i ∈ Old.area n η o)
    (b : k < ι₀ o) (x : i ∈ Old.area n κ k) :
    ∃ l < o, i ∈ Old.area n η l ∧ ι₀ l = k := by
  have q := hSlice.slot o h
  have r : Glass.depth κ i.val k < Glass.depth η i.val o := by
    have c := Charted.strict b x
    rw [q.rank _ ((Set.ext_iff.mp q.zone _).mpr m)] at c
    exact Nat.lt_of_succ_lt_succ c
  obtain ⟨l,e,g,y⟩ := Glass.Slots.find r
  refine ⟨_,e,g,?_⟩
  have d := hSlice.slot l (e.trans h)
  have z := (Set.ext_iff.mp d.zone i).mpr g
  have t : mountSlot κ i (ι₀ l) = mountSlot κ i k := by
    rw [d.rank i z]
    unfold mountSlot
    omega
  exact le_antisymm (le_of_not_gt (fun u => (Charted.strict u x).ne t.symm))
    (le_of_not_gt (fun u => (Charted.strict u z).ne t))

theorem sums {D : Type*} [AddCommMonoid D]
    (h : o < η.1) (m : i ∈ Old.area n η o) {v w : ℕ → D}
    (out₁ : ∀ k < ι₀ o, i ∉ Old.area n κ k → v k = 0)
    (out₂ : ∀ l < o, i ∉ Old.area n η l → w l = 0)
    (pair : ∀ l < o, i ∈ Old.area n η l → v (ι₀ l) = w l) :
    ∑ k ∈ range (ι₀ o), v k = ∑ l ∈ range o, w l := by
  let s := (range o).filter fun t => i ∈ Old.area n η t
  have sub : s ⊆ range o := filter_subset _ _
  have q := hSlice.slot o h
  have r : ∑ l ∈ s, w l = ∑ l ∈ range o, w l :=
    sum_subset sub (fun l h z => out₂ l (mem_range.mp h) (fun w => z (mem_filter.mpr ⟨h,w⟩)))
  rw [← r]
  symm
  apply sum_of_injOn ι₀ (hSlice.inj.mono (show (↑s : Set ℕ) ⊆ ↑(range η.1) from
    fun _ x => mem_range.mpr ((mem_range.mp (sub x)).trans h)))
  · intro l x
    obtain ⟨b,g⟩ := mem_filter.mp x
    have y := hSlice.slot l ((mem_range.mp b).trans h)
    exact mem_range.mpr ((Matching.earlier y q ((Set.ext_iff.mp y.zone _).mpr g)
      ((Set.ext_iff.mp q.zone _).mpr m)).mpr (mem_range.mp b))
  · intro k x y
    refine out₁ k (mem_range.mp x) (fun g => ?_)
    obtain ⟨l,e,c,u⟩ := hSlice.before h m (mem_range.mp x) g
    exact y ⟨l,mem_filter.mpr ⟨mem_range.mpr e,c⟩,u⟩
  intro l x
  exact (pair _ (mem_range.mp (sub x)) (mem_filter.mp x).2).symm

end SliceOf

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
