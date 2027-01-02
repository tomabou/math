import NR15.Flag.LaxSafe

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



open NR15.Flag.Lax

structure LowerRows (n : ℕ) [NeZero n] (κ η : Replace.Packet F) (lit : Mem Bool) (N H a : ℕ) : Prop where
  enter : ∀ k < κ.1, ¬heavy n κ lit (Slice.sort N H a) k → ∃ o, Mount n κ η k o
  exit : ∀ l < η.1, ¬heavy n η lit (Slice.sort N H a) l → ∃ o, Mount n κ η o l

theorem trans (u : Mount n κ η k o) (v : Mount n η κ' o l) : Mount n κ κ' k l := by
  refine ⟨u.old,v.new,u.zone.trans v.zone,u.tip.trans v.tip,u.time.trans v.time,
    u.same.trans v.same,?_⟩
  intro i x
  exact (u.rank _ x).trans (v.rank _ (u.zone ▸ x))

theorem lower_rows {δ' : Fin n → Bool} (c : Charted n κ χ z) (b : Charted n η χ₁ z)
    (v : Loose χ κ lit N H a) (w : Wide n κ)
    (s : Trace n η κ') (q : Match.Straight n δ' κ') :
    LowerRows n κ κ' lit N H a := by
  obtain ⟨u⟩ := raw_rows c b
  have y := raw_wide c b w
  have m := loose_held b (move_loose c b v) y s
  constructor
  · intro k h j
    have r := u.enter k h
    have x := b.tape.pivot _ r.new
    have t : ¬heavy n η lit (Slice.sort N H a) (u.f k) := by
      rw [Slice.heavy,← r.zone]
      exact j
    obtain ⟨_,z⟩ := m _ r.new _ x (shallow_cover b.tape r.new x t)
    exact ⟨_,trans r z⟩
  intro l h j
  have x := q.pivot _ h
  have t := (shallow_cover q h x j).trans (shallow_fold s y _)
  obtain ⟨k,r⟩ := at_slot b m (shallow_depth b) h x t
  exact ⟨_,trans (u.exit _ r.old) r⟩

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

