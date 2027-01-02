import NR15.Flag.MatchingRefresh
import NR15.Flag.LaxScore
import NR15.Flag.LaxCounts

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

theorem raw_wide (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (w : Wide n κ) : Wide n η := by
  intro k u
  obtain ⟨o,p⟩ := placed b a u (b.tape.pivot _ u)
  change ¬Tiny (Old.area n η k)
  rw [p.zone]
  exact w _ p.new

theorem big_raw (u : Read (orderTag n κ) 0 xs) (w : Wide n κ)
    (c : a₀ ∈ Fold.fold xs) : ¬ Tiny a₀.domain := by
  obtain ⟨d,s,t⟩ := subdomain c
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem s
  have g := peel_before u
  rw [Read,Nat.zero_add] at g
  have e : Old.area n κ zs.length = a₀.domain := (Set.ext g.1.area).trans t
  rw [← e]
  exact w _ g.1.valid

theorem folded (u : Trace n κ η) (w : Wide n κ) :
    ∃ xs, Reduce.Stack n κ xs ∧ Reduce.Stack n η (Fold.fold xs) := by
  obtain ⟨xs,a,b⟩ := u
  refine ⟨xs,a,?_⟩
  have h : broad (Fold.fold xs) = Fold.fold xs := by
    apply List.filter_eq_self.mpr
    intro c x
    simp [tiny,big_raw a.2 w x]
  rwa [h] at b

open Actual.Gauge
theorem wide_trim (r : Admissible ψ ρ π q γ)
    (tape : Upper.Kept (orderTag n κ).Known false 0 γ ψ π p q P A₀)
    (l : κ.1 = γ.nodes) (odd : ∀ i, q i % 2 = 1) (fee : ∀ i, π i = fees i.val)
    (w : Wide n κ) :
    Rests (axisChange ρ (trim n κ fees).2.1) i ∧ rawFee n (trim n κ fees).2.2 i = π i := by
  obtain ⟨xs,k,_,u,Y,Q,v,t,pa⟩ := Mixed.forest tape odd
  have left := r.along t
  have path := Reduce.stack u (l.trans k.symm)
  have d := v.partners left.large left.swaps
  have f : Reduce.Peel.Gathers ρ (Spin.Fold.fold xs) π (trim n κ fees) :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  have c : axisChange ρ (trim n κ fees).2.1 =
      byPair ρ (totalMix ρ (twos (Spin.Fold.fold xs))) :=
    congrArg (byPair ρ) (funext fun j => (f.2.1 j).1)
  have m (a) (e : a ∈ twos (Fold.fold xs)) : i ∉ a.domain := by
    obtain ⟨x,y⟩ := List.mem_filter.mp e
    exact (big_raw u w x (of_decide_eq_true y)).elim
  rw [c]
  exact ⟨still_rows d m,(f.2.2 i).trans (by rw [posted,(mix_idle d m).2,add_zero])⟩

theorem wide_idle (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (w : Wide n (logbook y)) :
    Rests (axisChange ρ (Observed.stack n y).2.1) i ∧
      rawFee n (Observed.stack n y).2.2 i = leafPrice n y i := by
  rw [observed_eq]
  exact wide_trim (h.of_matches g.leaves g.zone.subset) g.kept g.count
    (Retie.sign_odd (shade n y)) (fun i => (pad_axis _ _ i).symm) w


theorem wide_still (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (w : Wide n (logbook y)) :
    axisChange ρ (Observed.stack n y).2.1 = 1 ∧
    ∀ i, Actual.Gauge.rawFee n (Observed.stack n y).2.2 i = leafPrice n y i := by
  have p := fun i => wide_idle (i:=i) g h w
  exact ⟨Matrix.ext (fun i => (p i).1.row),fun i => (p i).2⟩

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

