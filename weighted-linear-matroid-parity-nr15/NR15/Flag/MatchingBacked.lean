import NR15.Flag.MatchingIdle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


open NR15.Filtered NR15.Root.Slice NR15.Root.Needles
open Spin.Deferred.Nested Spin.Deferred.Nested.Cut
variable {m : Menu n} {J K : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}
    {N H a : ℕ} {lit : Mem Bool}
    {x : Tableau F} {ρ ψ : Fin n → Fin n}


theorem unaltered (w : Laurel.Preserved n (proxy x η) (proxy x κ) (chosen n N H a η lit ν))
    (h : k ≤ η.1) :
    chain (Reel.step n η) (unmarked n η ν lit N H a) k =
    chain (Reel.step n κ) (unmarked n κ ν lit N H a) k := by
  have v : η.1 = κ.1 := w.count
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : Old.area n κ k = Old.area n η k := w.group k h
    have u : unmarked n κ ν lit N H a k ↔ unmarked n η ν lit N H a k :=
      ⟨by_zone e,by_zone e.symm⟩
    rw [Filtered.chain,Filtered.chain,ih (by omega),u]
    by_cases c : unmarked n η ν lit N H a k
    · rw [ite_eq_left c,ite_eq_left c]
      have b : k < η.1 := h
      rw [Pine.equal b (b.trans_eq v) (w.same k ⟨b,c⟩)]
    rw [ite_eq_right c,ite_eq_right c]

theorem Rows.backed (u : Rows n κ η)
    (c : Match.Straight n χ κ) (b : Match.Straight n χ₁ η)
    (w : Laurel.Preserved n (proxy x η) (proxy x κ') (chosen n N H a η lit ν)) :
    Tidy.backed κ lit N H a ν J = Tidy.backed κ' lit N H a ν J := by
  have v : η.1 = κ'.1 := w.count
  unfold Tidy.backed Slice.through
  rw [u.reorder c b,unaltered w le_rfl,v]

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

