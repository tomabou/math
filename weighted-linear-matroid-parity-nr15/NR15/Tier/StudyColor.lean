import NR15.Tier.StudyReplayEnd

/-! Recovering a trial by a contragredient solve preserves its
colour, since the inverse system is block diagonal by colour. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit NR53.Phase
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Wedge
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {t : Stage F} {x : Digit.Frame F}

theorem monochrome {u : Fin n → F} {s : Fin n → ℤ} {c : ℤ} {W : Fin n → Fin n → F}
    (a : Function.Injective (extend W : (Fin n → F) →ₗ[F] _))
    (m : ∀ i k, W i k ≠ 0 → s k = s i)
    (b : ∀ i, s i ≠ c → (Matrix.of W *ᵥ u) i = 0) :
    ∀ i, u i ≠ 0 → s i = c := by
  let v := fun i => if s i = c then 0 else u i
  have h : Matrix.of W *ᵥ v = 0 := by
    funext i
    by_cases l : s i = c
    · simp only [mulVec,dotProduct,of_apply,Pi.zero_apply]
      apply sum_eq_zero
      intro j _
      by_cases w : W i j = 0
      · exact mul_eq_zero_of_left w _
      exact mul_eq_zero_of_right _ (ite_eq_left ((m i j w).trans l))
    refine Eq.trans ?_ (b i l)
    simp only [mulVec,dotProduct,of_apply]
    apply sum_congr rfl
    intro j _
    by_cases w : W i j = 0
    · simp [w]
    exact congrArg (W i j * ·) (ite_eq_right (fun e => l ((m i j w).symm.trans e)))
  have y := regular_of_columns a v h
  intro i r
  by_contra w
  exact r ((ite_eq_right w).symm.trans (congrFun y i))

namespace Witness
variable (b : Witness t x) (a : Mem F)

theorem label_side (i k : Fin b.n) (q : b.label i = b.label k) : b.s i = b.s k := by
  obtain ⟨j,rfl⟩ := b.legs.surjective i
  obtain ⟨l,rfl⟩ := b.legs.surjective k
  have e : j.1 = l.1 := (Prod.mk.inj ((grouped b.τ).same j l q)).1
  refine (b.old.side j).trans (Eq.trans ?_ (b.old.side l).symm)
  exact congrArg (fun k => if k ∈ take t x then (1:ℤ) else -1) e

theorem external_mono {c : ℤ} (m : ∀ i, b.src a i ≠ 0 → b.s i = c) :
    ∀ i, b.external a i ≠ 0 → b.s i = c := by
  obtain ⟨⟨E,V,_,_,_,T,D,g,M,d,_⟩,u,K,W,r,v⟩ :=
    Wire.Reader.frame b.q b.c b.sync.pair b.cert.openFrame.ordered b.cert.sums
  let z := seed (t:=t) (x:=x) a
  obtain ⟨U,_,h,_⟩ := replayed d r (matched b.τ) (partner_eq b.env.names) z.2.2
  apply monochrome v.injective
  · rw [← b.q.filed.trace.paint]
    exact v.side
  intro i l
  have e : Matrix.of W *ᵥ b.external a = U.cov (b.src a) :=
    (work d.sound.dim v (compact z)).trans h
  rw [e]
  apply U.coGoes
  intro k w
  by_contra y
  exact l ((b.label_side _ _ w).symm.trans (m k y))

end Witness
end NR15.Tier.Study
