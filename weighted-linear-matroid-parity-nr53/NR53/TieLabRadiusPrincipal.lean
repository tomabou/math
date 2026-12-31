import NR53.TieLabRadiusRecover
import NR53.DunlinRecoverReady

/-! Restrict only changed real labels and all virtual sites. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart.Witness
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {X Y : List (Fin n)} {V : Selection p}
open Spin Spin.Deferred
variable {Z₀ : List (Fin n)} {s₀ σ π₀ p₀ : Fin n → ℤ}
  {γ ξ : ℤ} {Ω : Set (Fin n)}
  {E₀ B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u : Ext F (Fin n → F)}
open NR53.Branched.Rescan.Period Recovery.Extract
variable {U G₀ : Type} [Fintype U] {W : Family F (Fin n) U}
  {R : Hubs W G₀} {c : Cabinet F} {P : G₀ → FamilyOut F (Fin n)}
  {S₀ : Set G₀} {Z : Finset (Fin n)} {g₀ : Fin n → Prop}
variable {γ' : ℤ} {V₂ : Selection p}
open Wedge.Spin.RangeTest
variable {J₀ : Selection p} {M₀ : Set (Fin n)} {G₁ : Set G₀}

def Restricted (a : Layout p S n) (M : Set (Fin n)) (V : Selection p) :=
  ∀ i ∈ V, ∀ b, a.leg (i,b) ∈ M

theorem Restricted.order (e : Restricted (layout τ) M₀ V)
    (h : Y.Perm ((layout τ).order V)) : ∀ i ∈ Y, i ∈ M₀ := by
  intro i j
  obtain ⟨v,t,b,rfl⟩ := (layout τ).real.mp (h.mem_iff.mp j)
  exact e v t b

theorem Restricted.after (e : Restricted (layout τ) M₀ (J ∆ K))
    (h : Z₀.Perm ((layout τ).order V)) (k : ∀ i ∈ Z₀, i ∈ M₀) :
    Restricted (layout τ) M₀ ((J ∆ V) ∆ K) := by
  intro i j b
  by_cases a : i ∈ V
  · exact k _ (h.mem_iff.mpr ((layout τ).real.mpr ⟨i,a,b,rfl⟩))
  apply e i _ b
  simpa [mem_symmDiff,a] using j

/-! Keep the actual rival word in the principal test. -/
theorem fixed_test
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (leg : Legal p₀ s D₀)
    (c : Replacement α Ω π σ p₀ s γ ξ Q₀ A₀ u Z₀ q t P₀ A₁ B₀ E₀ X)
    (a : Restored α Ω π σ p₀ γ ξ D₀ A₀ Z₀ q H)
    (prices : Rates (layout τ) J w L (twist Z₀ π))
    (outside : ∀ i : ↥S, p₀ ((layout τ).unit i) = twist Z₀ π ((layout τ).unit i))
    (basis : BaseForm A J S (layout τ) (physical H)) (v : Tight A w L J S K T)
    (m : Preserves A₀ M₀) (h : Ω ⊆ M₀) (keys : Restricted (layout τ) M₀ (J ∆ K)) :
    ∃ y ∈ generatedBy Q₀, probe (exactForm p₀ D₀) ((layout τ).removed T) M₀ y ≠ 0 := by
  have sep : ∀ i ∈ (layout τ).removed T, i ∉ α.zone :=
    fun i h => Aligned.separate ⟨area,cycles_both pairs⟩ T i (mem_toList.mpr h)
  obtain ⟨Y,b,r⟩ := c.build.ordered (cycles_both pairs _)
    (legs_nodup (layout τ).pair (nodup_toList _) (J ∆ K))
    (Aligned.real ⟨area,cycles_both pairs⟩ _)
  apply RangeTest.recover c leg a sep m h (keys.order r) b
  · rw [price_test prices outside r v.sub,symmDiff_symmDiff_cancel_left]
    exact v.exactCost
  rw [physical_test pairs area c.build b r,basis.test _ _ v.sub,symmDiff_symmDiff_cancel_left]
  exact v.basis

/-! Allow the restored witness and the executed optimum to differ behind cuts. -/
theorem alternative
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (valid : Deferred.Ready α Ω π σ p₀ s γ ξ Q₀ A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p₀ s D₀)
    (rates : Rates (layout τ) J w L π)
    (outside : ∀ i : ↥S, p₀ ((layout τ).unit i) = π ((layout τ).unit i))
    (rep : Branched.Represents A J S (layout τ) ((scalarRow D₀).comp A₀.toLinearMap))
    (ref : 2 * cost w J₀ = 2 * cost w J + γ)
    (v : Tight A w L J₀ S K T)
    (m : Preserves A₀ M₀) (h : Ω ⊆ M₀) (keys : Restricted (layout τ) M₀ (J ∆ K)) :
    ∃ y ∈ generatedBy Q₀, probe (exactForm p₀ D₀) ((layout τ).removed T) M₀ y ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c₀,z⟩ := valid.complete o base a leg
  obtain ⟨V,u⟩ := restored_word pairs c₀
  have g := realized_price rates u z
  have e : cost w J₀ = cost w (J ∆ V) := by omega
  exact fixed_test pairs area leg c₀ z (restored_rates rates u) (restored_values outside u)
    (restored_form u rep z) ((same_ties e).mp v) m h (keys.after u (fun i b => h (z.hidden i b)))

/-! Read the projected test on the currently exposed root matrix. -/
theorem principal
    (st : Stacked R c P) (par : Parallel Q₀ (Join P S₀))
    (leg : Legal p₀ s D₀) (valid : ValidAt Ω Q₀ p₀ s)
    (a : matrixForm W.form = D₀) (b : Stock.axisPrice n c = p₀)
    (u : ∃ y ∈ generatedBy Q₀, probe (exactForm p₀ D₀) ((layout τ).removed T) (zone R G₁) y ≠ 0) :
    Achievable (startHubs R c.1.1) (S₀ ∩ G₁) (Units τ) T := by
  have h : Skew.Hubs.Shape (startHubs R c.1.1) (Stock.axisPrice n c)
      (Front.paint n c.1.1) P :=
    ⟨(st.saved.shape paint_odd).real,(st.saved.shape paint_odd).place⟩
  obtain ⟨y,t,d⟩ := u
  subst p₀ D₀
  exact RangeTest.project h st.root.priced valid leg.zero_slack par t d

end NR53.Branched.Restart.Witness
