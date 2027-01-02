import NR15.Tier.CnStorm
import NR15.Visible.Scan
import NR15.Visible.Restore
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

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}


open NR53.Branched.Rescan
namespace Pinnacle.Express
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {i₀ j₀ : Fin n} {N H a : ℕ} {Δ : Set (Fin n)}



open NR15.Tier.Track NR15.Flag.RT
variable {gate gate₁ : Set (Fin n) → Prop} {rel : Fin n → Fin n → Prop}
    {φ : Fin n → Fin n} {σ : Fin n → ℤ} {R : FamilyOut F (Fin n)}
    {w : Bool} {ι₀ : ℕ → ℕ} {η : Replace.Packet F} {χ₁ : Fin n → Bool}
namespace Arc

theorem admit
    (r : Upper.Kept (Resonant gate₁ Δ (orderTag n κ).Known) true 0 γ root π q σ R A₀)
    (st : Match.Straight n χ κ) (fit : FitsInside γ.full A₀ J) (count : κ.1 = γ.nodes)
    (closed : ∀ L, gate L → ∀ i ∈ L, i ∈ Δ → φ i ∈ Δ)
    (check : ∀ L, gate L → (∃ i ∈ L, i ∈ Δ) → gate₁ L)
    (down : ∀ L U, L ⊆ U → gate U → gate L) :
    Gated κ π J (neighbours φ) Δ gate := by
  intro k h b
  exact scan_all r st fit count (closed _ b) (fun _ m => check _ (down _ _ m b))
    k h (Set.Subset.refl _)

def Aural (κ : Replace.Packet F) (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (rel : Fin n → Fin n → Prop) (Δ : Set (Fin n)) (y : Cabinet F) (X : Set (Fin n)) :=
  ∀ k < κ.1, Old.area n κ k ⊆ X →
    (∃ i ∈ Old.area n κ k, 0 < depthOf y i) →
    (∀ i ∈ Old.area n κ k, ∀ j ∈ Old.area n κ k, currentPin n y i = currentPin n y j) →
    Heard κ π J rel Δ k

theorem Gated.aural {χ' : Fin n → Bool}
    (heard : Gated κ π J rel Δ gate)
    (u : Charted n κ χ z) (v : Fallen n z T y δ)
    (t : Roots root (currentPin n y) χ' q (piles n y) K M)
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (paid : ∀ i, π i ≠ p i → due n κ gate i ≤ T) :
    Aural κ π J rel Δ y (Intake.chosen (currentPin n y) π p) := by
  intro l x sub a same
  obtain ⟨j,b,m⟩ := a
  obtain ⟨i,c,g⟩ := sub b
  have e := v.height i
  have d : currentPin n y i = currentPin n y j := g
  have hi : depthOf y i ≠ 0 := mt (roots_parallel t d).mp m.ne'
  obtain ⟨k,r,h,z₀⟩ := u.reverse_event (show δ i < depthOf z i by omega)
  have s : Old.area n κ l ⊆ Old.area n κ k := by
    intro j' a
    have v₀ := d.trans (same j b j' a)
    have m : depthOf y j' ≠ 0 := mt (roots_parallel t v₀).mpr hi
    have d₀ := v.synchronized v₀.symm
    obtain ⟨f,w⟩ := v.lines
    apply u.coincide r h
    · have := v.height j';omega
    rw [← u.level_at r h,← z₀]
    exact (w.common i j' v₀).2.2 _ le_rfl |>.symm
  apply heard l x
  by_contra w
  have b := gate_pass u v (paid i c) (k:=k) ?_ r h
  · exact b.ne z₀.symm
  intro o t m f a
  have e : k ≤ o := by
    by_contra! b
    have l := Charted.strict b m
    have := u.above_eq r h
    have := u.above_eq t m
    omega
  exact w (down _ _ (s.trans (fun _ x => (u.upper h x e t).mp m)) a)

theorem free
    (h : ∀ L, gate L → mass (Slice.sort N H b) χ L ≤ N*b ∧ Disjoint L X) :
    burden n N H b κ χ X i ≤ due n κ gate i := by
  apply sum_le_sum
  intro k t
  split
  · rename_i a
    rw [ite_eq_left (And.intro a.1 (show ¬gate (Old.area n κ k) from fun e =>
      a.2.elim (fun j => j.not_ge (h _ e).1) (fun j => j (h _ e).2)))]
  exact Nat.zero_le _

end Arc
end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil

