import NR15.Flag.LaxRules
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


open Actual.Gauge Branched.Rescan
variable {Q P₂ P₀ : FamilyOut F (Fin n)} {ζ ξ : Upper (Fin n)}
 {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
 {K₀ K₁ : Form F (Fin n → F)} {names : Mem ℕ} {virtual : Mem Bool} {V : Grid F} {M : ℕ}

set_option maxHeartbeats 1100000 in
theorem Rules.refresh_lower (v : Rules n N H a κ lit π ν)
    (old : Upper.Kept (A₁).Known true 0 ξ f π p (signs χ) P₀ E)
    (count : κ.1 = ξ.nodes) (ripe : Ripe ξ)
    (a₀ : Charted n κ χ y) (wide : Wide n κ) (short : Loose χ κ lit N H a)
    (eq : leafPrice n y = π) (t : ∀ i, TrueDepth (piles n y i))
    (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (s : Observed.Source n d y)
    (w : Dispatched n d y ψ ρ V names virtual γ P A₀ K₀ ζ Q E₁ q P₂ E₂ K₁)
    (tally : Depth n κ (Weave.marked N H b χ κ) T)
    (ticket : Tidy.Invoice n κ ν W) :
    axisChange ρ (Observed.stack n y).2.1 = 1 ∧
    Depth n (Observed.stack n y).1 (Weave.marked N H b χ (Observed.stack n y).1) T ∧
    Tidy.Invoice n (Release.report n d y).1 ν W ∧
    Tidy.backed κ lit N H a ν K = Tidy.backed (Release.report n d y).1 lit N H a ν K := by
  have b₀ := charted_raw g s t
  have e := w.shaved
  have j := w.renewed
  have o := (Needles.straight e.tape e.ripe e.length).1
  obtain ⟨f₀⟩ := raw_rows a₀ b₀
  have u := lower_rows a₀ b₀ short wide e.trace o
  have q₀ := raw_wide a₀ b₀ wide
  obtain ⟨one,y₀⟩ := wide_still g h q₀
  have p₀ := (funext y₀).trans eq
  let x₀ : Tableau F := ((n,fun _ => false,fun _ _ => 0),(Observed.stack n y).2.2)
  have m₀ := v.ready_lower (x:=x₀) a₀ o u old count ripe (legal_kept e.tape e.ripe e.length)
    ((sorted_raw s).trim e.trace) (congrFun p₀)
  have r := preserved_upper (x:=x₀) e.tape e.length j.tape j.played (fun _ _ => rfl) m₀
  have l := g.kept
  rw [eq] at l
  obtain ⟨t,c⟩ := raw_ticket f₀ old l count g.count ripe ticket
  have i := fold_ticket e.trace q₀ c t
  exact ⟨one,fold_depth e.trace q₀ (f₀.depth tally),
    retie_ticket i (Observed.stack n y).2.2,u.backed a₀.tape o r⟩

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

