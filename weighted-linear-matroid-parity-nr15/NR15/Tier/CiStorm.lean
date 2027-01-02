import NR15.Tier.CgStorm
import NR15.Flag.RRMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


def Gated (κ : Replace.Packet F) (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (rel : Fin n → Fin n → Prop) (Δ : Set (Fin n)) (gate : Set (Fin n) → Prop) :=
  ∀ k < κ.1, gate (Old.area n κ k) → Heard κ π J rel Δ k

theorem Heard.agree (v : Heard κ π J rel Δ k)
    (w : Staged κ π J k X τ p A₀) :
    Audible rel Δ X τ p A₀ := by
  obtain ⟨L,q,s,B,r,h⟩ := v
  have eq := r.set.trans w.set.symm
  subst L
  exact h.transfer r.spin w.spin r.confined w.confined
    (fun i x => (r.base i x).trans (w.base i x).symm)
    (fun i x => (r.tips i x).trans (w.tips i x).symm)
    (fun i x => (r.cols i x).trans (w.cols i x).symm)
    (fun i x j y => (r.form i x j y).trans (w.form i x j y).symm)

theorem Gated.tape (u : Gated κ π J rel Δ gate)
    (st : Match.Straight n χ κ)
    (h : Upper.Kept (orderTag n κ).Known r 0 γ root π p s P A₀)
    (raw : FitsInside γ.full A₀ J) :
    Upper.Kept (Restricted gate rel Δ (orderTag n κ).Known) r 0 γ root π p s P A₀ := by
  have z : Oversee κ π J χ (orderTag n κ).Known (Restricted gate rel Δ (orderTag n κ).Known) := by
    refine ⟨st,fun _ _ _ _ _ _ _ _ _ h => h,?_⟩
    intro k L π p σ l i x B c d
    exact ⟨c,fun g => (u _ c.valid (d.set ▸ g)).agree d⟩
  exact z.upper h (by intro k h;omega) (fun _ _ => rfl) raw

set_option maxHeartbeats 1600000 in
theorem Gated.retie
    (u : Gated κ π (physical (forestForm K A₀)) rel Δ gate)
    (st : Match.Straight n χ κ) (st' : Match.Straight n χ (Retie.next n κ fees))
    (h : Upper.Kept (orderTag n κ).Known r 0 γ root π p s P A₀)
    (len : κ.1 = γ.nodes) (fee : ∀ i, fees i.val = π i)
    (odd : ∀ i, s i % 2 = 1) (uni : γ.uniform s) (blank : Blank γ.full K)
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (safe : ∀ k < κ.1, gate (Old.area n κ k) → Disjoint (Old.area n κ k) γ.hidden) :
    Gated (Retie.next n κ fees) π (physical (forestForm K A₀)) rel Δ gate := by
  let j := Retie.job n κ fees
  let e : Fin n ≃ Fin j.width := Equiv.refl _
  have b : Postorder.Readable j e π ∅ (forestForm K A₀) :=
    ⟨fee,fun _ => iff_of_false Bool.false_ne_true id,fun _ t => t.elim⟩
  have c : (j.archive e).Span 0 j.count γ.zone := by
    have g := h.taped.span
    rw [zero_add,← len] at g
    exact g
  have v : Scope κ fees π (forestForm K A₀) χ gate :=
    ⟨st',b.feed (Postorder.sound c),down⟩
  have init : Start κ (job κ fees) π 0 γ.zone π :=
    ⟨⟨.refl _ _,∅,fun z => ⟨z,fun _ => rfl⟩,confined_id _ _,Set.empty_disjoint _,(orderTag n κ).first⟩,
      ⟨.refl _ _,fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,
        (job κ fees).first⟩,b.initial _,fun _ _ => rfl,by intro i x;omega⟩
  have raw := h.clean.build.surface blank
  intro k h₀ g
  change k < κ.1 at h₀
  rw [area h₀ fees] at g
  exact v.upper (u.tape st h raw) init raw odd uni (safe k h₀ g) (Nat.zero_le _) (by omega) g

end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

