import NR15.Flag.LaxInvoice
import NR15.Flag.LaxShallow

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

def Loose (χ : Fin n → Bool) (κ : Replace.Packet F) (lit : Mem Bool) (N H a : ℕ) :=
  ∀ k < κ.1, ∀ l < κ.1, k ≠ l → Old.area n κ k = Old.area n κ l →
    χ (Old.pin n κ k) = χ (Old.pin n κ l) → heavy n κ lit (Slice.sort N H a) k

theorem loose (h : Coat.Short χ κ) : Loose χ κ lit N H a :=
  fun _ x _ y z f g => (z (h _ x _ y f g)).elim

theorem move_loose (c : Charted n κ χ z) (b : Charted n η χ₁ z)
    (h : Loose χ κ lit N H a) : Loose χ η lit N H a := by
  obtain ⟨u⟩ := raw_rows c b
  intro k x l y r t e
  have v := u.exit _ x
  have w := u.exit _ y
  have m := h _ v.old _ w.old
    (by intro a;exact r (by rw [← u.right _ x,← u.right _ y,a]))
    (v.zone.trans (t.trans w.zone.symm)) (by rw [v.tip,w.tip,e])
  rwa [Slice.heavy,← v.zone]

theorem loose_safe (c : Charted n κ χ₁ z) (p : Loose χ κ lit N H a) (w : Wide n κ) :
    Safe n κ (shallow κ lit N H a) := by
  refine ⟨fun k h _ => w _ h,?_⟩
  rintro k h ⟨i,x,e⟩ r u
  have h₀ := Nat.lt_of_succ_lt h
  have v : Old.pin n κ k = Old.pin n κ (k+1) := by simp only [Old.pin,u]
  exact shallow_under c.tape h₀ x e (p _ h₀ _ h (Nat.ne_of_lt (Nat.lt_succ_self k)) r (by rw [v]))

theorem loose_held (c : Charted n κ χ₁ z) (p : Loose χ κ lit N H a) (w : Wide n κ)
    (s : Trace n κ η) : Held n κ η (shallow κ lit N H a) := by
  obtain ⟨xs,m,y⟩ := s
  intro k h i x t
  have r := shallow_under c.tape h x t
  exact (loose_safe c p w).trim m y h ⟨i,x,t⟩
    (fun j u => shallow_cover c.tape h u r)

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

