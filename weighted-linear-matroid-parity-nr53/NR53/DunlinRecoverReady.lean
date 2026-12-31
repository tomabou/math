import NR53.DunlinRecoverWords
import NR53.DunlinRealRow
import NR53.WideLabCompleted

/-! Recover an actual completed basis and the precise fee increment from a scalar row representing all real candidates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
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

theorem restored_form
    (h : Z₀.Perm ((layout τ).order V))
    (rep : Branched.Represents A J S (layout τ) ((scalarRow D₀).comp A₀.toLinearMap))
    (z : Restored α Ω π σ p₀ γ ξ D₀ A₀ Z₀ q H) :
    BaseForm A (J ∆ V) S (layout τ) (physical H) := by
  have v : Branched.Represents A (J ∆ V) S (layout τ) (scalarRow H) := by
    refine rep.rotate (Finset.Subset.refl S) z.nodup (restored_domain h) ?_
    intro a
    change vac (D₀.C (A₀ ((toggle F Z₀).symm a))) ≠ 0 ↔ vac (H.C a) ≠ 0
    rw [z.equation]
    simp [z.nonzero]
  apply v.canonical
  exact v.vacuum.mp (show vac (H.C 1) ≠ 0 by rw [H.one,map_one];exact one_ne_zero)

theorem realized_price (r : Rates (layout τ) J w L π)
    (h : Z₀.Perm ((layout τ).order V))
    (z : Restored α Ω π σ p₀ γ ξ D₀ A₀ Z₀ q H) :
    2 * cost w (J ∆ V) = 2 * cost w J + γ := by
  have d := cost_perm r h
  rw [z.price] at d
  omega

/-! The reference cost is attained by some real basis at every step. The basis is a proof witness and is not queried by the search. -/
theorem reference_exists
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (valid : Deferred.Ready α Ω π σ p₀ s γ ξ Q₀ A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p₀ s D₀)
    (rates : Rates (layout τ) J w L π)
    (outside : ∀ i : ↥S, p₀ ((layout τ).unit i) = π ((layout τ).unit i))
    (rep : Branched.Represents A J S (layout τ) ((scalarRow D₀).comp A₀.toLinearMap)) :
    ∃ K, Completed A K S ∧ 2 * cost w K = 2 * cost w J + γ ∧
      ∀ T, T ⊆ S →
        ((∃ y ∈ tightSet Q₀, testAxes (exactForm p₀ D₀) ((layout τ).removed T) y ≠ 0) ↔
          ∃ J', Tight A w L K S J' T) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c₀,z⟩ := valid.complete o base a leg
  obtain ⟨V,h⟩ := restored_word pairs c₀
  have y := restored_form h rep z
  exact ⟨_,y.basis,realized_price rates h z,fun _ sub =>
    after_restoration pairs area leg c₀ z (restored_rates rates h)
      (restored_values outside h) y sub⟩

/-! The current virtual cost, together with any correct reference basis of that cost, suffices to test every residual set. No tie-breaking rule for hidden real cards is assumed. -/
theorem same_ties (a : cost w J = cost w K) {Y : Selection p} :
    Tight A w L J S Y T ↔ Tight A w L K S Y T := by
  have r : slack w L J S Y T = slack w L K S Y T := by
    simp only [slack,potential,a]
  exact ⟨fun h => ⟨h.basis,h.sub,r ▸ h.exactCost⟩,
    fun h => ⟨h.basis,h.sub,r.symm ▸ h.exactCost⟩⟩

theorem period_root
    {τ : Reprice.Task (Ordinary.Name p (Substitute.Pool.chosen r l.2)) n}
    (st : Stacked R c P) (par : Parallel Q₀ (Join P (others R g₀)))
    (a : matrixForm W.form = D₀) (b : Stock.axisPrice n c = p₀)
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (valid : Deferred.Ready α Ω π σ p₀ s γ ξ Q₀ A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (v : α.uniform σ) (leg : Legal p₀ s D₀)
    (rates : Rates (layout τ) J w L π)
    (outside : ∀ i : ↥(Substitute.Pool.chosen r l.2), p₀ ((layout τ).unit i) = π ((layout τ).unit i))
    (rep : Branched.Represents A J (Substitute.Pool.chosen r l.2) (layout τ)
      ((scalarRow D₀).comp A₀.toLinearMap))
    (ref : 2 * cost w K = 2 * cost w J + γ) :
    Stock.Reflects (l:=l) R c g₀ (Units τ) A w L K := by
  obtain ⟨J',_,u,y⟩ := reference_exists pairs area valid o base v leg rates outside rep
  have eq : cost w J' = cost w K := by omega
  intro T sub
  rw [upper_root st par leg valid.valid a b,y T sub]
  exact exists_congr fun _ => same_ties eq

end NR53.Branched.Restart
