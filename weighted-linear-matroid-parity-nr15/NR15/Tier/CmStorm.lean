import NR15.Tier.CiStorm
import NR15.Tier.ChStorm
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


open Cedar NR15.Tier.Track NR15.Root.Needles NR15.Flag.Lax
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Front
variable {z : Cabinet F} {ι₀ : ℕ → ℕ} {χ₁ : Fin n → Bool} {r' : Bool}

theorem Gated.reordered
    (cp : Comparable n κ η ι₀ χ χ₁ π)
    (v : Upper.Kept (orderTag n η).Known r 0 γ root π p s P A₀)
    (raw : FitsInside γ.full A₀ J) (count : η.1 = γ.nodes)
    (h : Gated κ π J rel Δ gate) :
    Gated η π J rel Δ gate := by
  have mode : Oversee η π J χ₁ (orderTag n η).Known
      (Stamped η π J (orderTag n η).Known) :=
    ⟨cp.second,fun _ _ _ _ _ _ _ _ _ a => a,fun _ _ _ _ _ _ _ _ _ a b => ⟨a,b⟩⟩
  have w := mode.upper v (by intro i t;omega) (fun _ _ => rfl) raw
  intro k e g
  obtain ⟨L,π',p,s,l,j,v,B,t,m⟩ := at_upper w (Nat.zero_le k) (by omega)
  have d := cp.slot k e
  obtain ⟨L',π₁,p₁,B₁,x,z⟩ := h (ι₀ k) d.old (d.zone.symm ▸ g)
  have eq := x.set.trans (d.zone.trans m.set.symm)
  subst L'
  exact ⟨L,π',stretch p j l,B,m,cp.equal e x m z⟩

theorem decrease (s : SliceOf n κ η ι₀) :
    due n η gate i ≤ due n κ gate i := by
  unfold due
  apply Finset.sum_le_sum_of_injOn ι₀ s.inj
  · exact Finset.image_subset_iff.mpr fun _ h =>
      Finset.mem_range.mpr (s.slot _ (Finset.mem_range.mp h)).old
  · intro k h
    have y := s.slot k (Finset.mem_range.mp h)
    rw [y.zone,y.time]
  exact fun _ _ _ => Nat.zero_le _

set_option maxHeartbeats 1700000 in
theorem Gated.raw
    (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (old : Upper.Kept (orderTag n κ).Known r 0 γ root π p (signs χ) P A₀)
    (v : Upper.Kept (orderTag n η).Known r' 0 ζ ρ π q (signs χ₁) Q A₁)
    (fit : FitsInside ζ.full A₁ J)
    (count : κ.1 = γ.nodes) (cnt : η.1 = ζ.nodes) (ripe : Ripe γ)
    (h : Gated κ π J rel Δ gate) :
    Gated η π J rel Δ gate ∧ (∀ i, due n η gate i ≤ due n κ gate i) ∧
      ∀ k < η.1, ∃ o < κ.1, Old.area n κ o = Old.area n η k := by
  obtain ⟨u⟩ := Matching.raw_rows a b
  have cp : Comparable n κ η u.g χ χ₁ π := by
    refine ⟨⟨a.tape.pivot,u.exit⟩,a.tape,b.tape,fun _ => Matching.verdict old count,
      fun _ => Matching.verdict v cnt,?_⟩
    intro k d
    have y := u.exit k d
    have z := (Needles.straight old ripe count).2 _ y.old
    have p := y.time
    change (κ.2.1.2 (u.g k)).2.2.2.1 = (η.2.1.2 k).2.2.2.1
    omega
  exact ⟨h.reordered cp v fit cnt, fun _ => decrease cp.toSliceOf,fun _ d =>
    ⟨_,(u.exit _ d).old,(u.exit _ d).zone⟩⟩

end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

