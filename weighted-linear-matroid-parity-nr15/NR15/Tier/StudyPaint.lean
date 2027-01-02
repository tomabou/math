import NR15.Tier.StudyFresh
import NR15.Tier.StudyCycle

/-! The final unpadded source occupies one colour. A basis change
inside an ordinary pair cannot create coefficients of the other colour. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit NR53.Phase
open NR53.Skew.Hubs NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Wedge
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

theorem side_iff {p : ℕ} (J : Selection p) (i : Chart.Axis p) {k : Bool}
    (v : i.1 ∈ J ↔ k = true) : basisSide J i = if k then 1 else -1 := by
  simp only [basisSide,v]

namespace Witness
variable (b : Witness t x) (a : Mem F)

def One : Prop :=
  ∃ k : Bool, ∀ i, b.small a i ≠ 0 → (i.1 ∈ after t x ↔ k = true)

theorem painted (h : b.One a) :
    ∃ k : Bool, MonoRow (side (Front.small b.n (Digit.height x))) k (b.external a) := by
  obtain ⟨k,m⟩ := h
  have s : ∀ i, b.src a i ≠ 0 → b.s i = (if k then 1 else -1) := by
    intro i w
    let f := b.legs
    obtain ⟨j,rfl⟩ := f.surjective i
    obtain ⟨z,rfl⟩ := (Study.split t.x.pairs (extra t.a)).surjective j
    cases z with
    | inr z => exact (w (b.extra_zero a z.1 z.2)).elim
    | inl z =>
      refine (b.old.side (Chart.up (extra t.a) z)).trans ?_
      have u := m z w
      have r : (Chart.up (extra t.a) z).1 ∈ take t x ↔ k = true := by
        rw [b.decoded.2]
        exact (Extra.mem_first _ _ _).trans u
      exact side_iff (take t x) (Chart.up (extra t.a) z) r
  refine ⟨k,fun i w => ?_⟩
  have e := b.external_mono a s i w
  rw [← b.q.filed.trace.paint] at e
  change (if side (Front.small b.n (Digit.height x)) i then (1:ℤ) else -1) = _ at e
  cases r : side (Front.small b.n (Digit.height x)) i <;> cases k <;> rw [r] at e <;> first | rfl | norm_num at e

end Witness

namespace Record
variable {σ : ℝ} {s : Passes F σ} (u : Record s) (j : SignedTerminal.Job F)

theorem tested_one (k : ℕ)
    (b : Witness (stage s j k) (reset (stage s j k) (u.sheet j k))) :
    b.One (u.a j k) := by
  obtain ⟨U,q⟩ := u.exact_all j k
  have y : after (stage s j k) (reset (stage s j k) (u.sheet j k)) = j.t.seed := u.stationary j k
  have p : Chart.Quotient (physical j.t.x (j.t.current s k))
      (after (stage s j k) (reset (stage s j k) (u.sheet j k))) (changed j.C U) := by rw [y];exact q.1
  have r : SameSide (after (stage s j k) (reset (stage s j k) (u.sheet j k))) (changed j.C U) := by
    rw [y];exact changed_same j.same _
  obtain ⟨R,v,_⟩ := b.gate p r (changed_alt j.alt U)
  obtain ⟨l,m⟩ := j.mono
  refine ⟨l,fun i w => ?_⟩
  rw [y]
  by_contra z
  apply w
  rw [b.entry_eq _ v]
  apply (change v _).coGoes
  intro g e
  change (SignedTerminal.trial j.t.x.pairs (u.a j k)) g = 0
  rw [q.2]
  apply U.coGoes
  intro f eq
  by_contra c
  have t := m f c
  rw [show f.1 = i.1 from (Prod.mk.inj (eq.trans e)).1] at t
  exact z t

end Record
end NR15.Tier.Study
