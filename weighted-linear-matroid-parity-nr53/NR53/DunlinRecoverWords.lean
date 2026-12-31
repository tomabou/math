import NR53.DunlinSeenPrice
import NR53.RestartWords
import NR53.DunlinPairBoth
import NR53.DunlinRestorePick
import NR53.DunlinBasisRotate

/-! The root test performed on the reopened cabinet is the exact price test of the upper dictionary. -/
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

section
open Spin Spin.Deferred
variable {Z₀ : List (Fin n)} {s₀ σ π₀ p₀ : Fin n → ℤ}
  {γ ξ : ℤ} {Ω : Set (Fin n)}
  {E₀ B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u : Ext F (Fin n → F)}
open NR53.Branched.Rescan.Period Recovery.Extract
variable {U G₀ : Type} [Fintype U] {W : Family F (Fin n) U}
  {R : Hubs W G₀} {c : Cabinet F} {P : G₀ → FamilyOut F (Fin n)}
  {S₀ : Set G₀} {Z : Finset (Fin n)} {g₀ : Fin n → Prop}

theorem upper_root
    (st : Stacked R c P) (par : Parallel Q₀ (Join P S₀))
    (leg : Legal p₀ s H) (valid : ValidAt Ω Q₀ p₀ s)
    (a : matrixForm W.form = H) (b : Stock.axisPrice n c = p₀) :
    Achievable (startHubs R c.1.1) S₀ (Units τ) T ↔
      ∃ y ∈ tightSet Q₀, testAxes (exactForm p₀ H) ((layout τ).removed T) y ≠ 0 := by
  have h : Skew.Hubs.Shape (startHubs R c.1.1) (Stock.axisPrice n c)
      (Front.paint n c.1.1) P :=
    ⟨(st.saved.shape paint_odd).real,(st.saved.shape paint_odd).place⟩
  rw [exact_cost_root leg valid par,← a,← b]
  exact (zero_grade h st.root.priced).symm

end

/-! Read the price of an arbitrary restored word without using any particular ordering inside the pairs. -/
section
open Spin
variable {Z₀ : List (Fin n)} {s₀ σ π₀ p₀ : Fin n → ℤ}
  {γ ξ : ℤ} {Ω : Set (Fin n)}
  {E₀ B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u : Ext F (Fin n → F)}

theorem price_test (a : Rates (layout τ) J w L π)
    (g : ∀ i : ↥S, p₀ ((layout τ).unit i) = π ((layout τ).unit i))
    (e : X.Perm ((layout τ).order V)) (sub : T ⊆ S) :
    weight π X = -(∑ i ∈ (layout τ).removed T, p₀ i) ↔
      slack w L J S (J ∆ V) T = 0 := by
  have f : weight π ((layout τ).cuts T) = ∑ i ∈ (layout τ).removed T, p₀ i := by
    have d (l : List (Fin n)) (h : l.Nodup) : weight π l = ∑ i ∈ l.toFinset, π i := by
      induction l with
      | nil => simp
      | cons i l ih =>
        obtain ⟨b,h⟩ := List.nodup_cons.mp h
        rw [weight_cons,List.toFinset_cons,sum_insert (by simpa),ih h]
    rw [d _ ((layout τ).singles _).1,Layout.cuts,toList_toFinset]
    apply sum_congr rfl
    intro i h
    obtain ⟨j,_,rfl⟩ := (layout τ).single.mp (mem_toList.mpr h)
    exact (g j).symm
  have v := a.block (V:=V) sub
  rw [fee_sum,f,← cost_perm a e] at v
  omega

/-! A physical root word in any pair order tests precisely the desired basis. -/
theorem physical_test (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (b : Built true α π q s P₀ A₀) (a : Pick α X)
    (e : X.Perm ((layout τ).order V)) (T : Selection r) :
    vac (H.C (fixedAxes F ((layout τ).removed T) * term F X.reverse)) ≠ 0 ↔
      NonsingularOn (physical H) ((layout τ).domain V T) := by
  let Y := (layout τ).cuts T
  have out : ∀ i ∈ Y, i ∉ α.zone := Aligned.separate ⟨area,cycles_both pairs⟩ T
  have d : (Y ++ X.reverse).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨(layout τ).singles T |>.1,List.nodup_reverse.mpr (b.distinct a),
      fun i h j t r => out i h (r.symm ▸ a.belongs j (List.mem_reverse.mp t))⟩
  have h : {i | i ∈ Y ++ X.reverse} = (layout τ).domain V T := by
    ext i
    simp only [Layout.domain,Layout.used,Set.mem_ofPred_eq,List.mem_append,List.mem_reverse,e.mem_iff,Y]
    exact or_comm
  change vac (H.C (term F Y * term F X.reverse)) ≠ 0 ↔ _
  rw [← show term F (Y++X.reverse) = _ from word_append _ _ _,← h,← Layout.corners]
  exact pf_test d

end

/-! D.3 and W.2. Detect tightness for each prescribed set of remaining singletons, allowing the hidden basis to change for every candidate. -/
section
open Spin Spin.Deferred
variable {Z₀ : List (Fin n)} {s₀ σ π₀ p₀ : Fin n → ℤ}
  {γ ξ : ℤ} {Ω : Set (Fin n)}
  {E₀ B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u : Ext F (Fin n → F)}

theorem after_restoration
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (leg : Legal p₀ s D₀)
    (c : Replacement α Ω π σ p₀ s γ ξ Q₀ A₀ u Z₀ q t P₀ A₁ B₀ E₀ X)
    (a : Restored α Ω π σ p₀ γ ξ D₀ A₀ Z₀ q H)
    (prices : Rates (layout τ) J w L (twist Z₀ π))
    (outside : ∀ i : ↥S, p₀ ((layout τ).unit i) = twist Z₀ π ((layout τ).unit i))
    (basis : BaseForm A J S (layout τ) (physical H)) (sub : T ⊆ S) :
    (∃ y ∈ tightSet Q₀, testAxes (exactForm p₀ D₀) ((layout τ).removed T) y ≠ 0) ↔
      ∃ K, Tight A w L J S K T := by
  have sep : ∀ i ∈ (layout τ).removed T, i ∉ α.zone :=
    fun i h => Aligned.separate ⟨area,cycles_both pairs⟩ T i (mem_toList.mpr h)
  rw [c.support leg a sep]
  have law (V : Selection p) (Y : List (Fin n)) (m : Pick α Y)
      (r : Y.Perm ((layout τ).order V)) :
      (weight (twist Z₀ π) Y = -(∑ i ∈ (layout τ).removed T, p₀ i) ∧
        vac (H.C (fixedAxes F ((layout τ).removed T) * term F Y.reverse)) ≠ 0) ↔
          Tight A w L J S (J ∆ V) T := by
    rw [price_test prices outside r sub,physical_test pairs area c.build m r,basis.test V T sub]
    exact ⟨fun h => ⟨h.2,sub,h.1⟩,fun h => ⟨h.exactCost,h.basis⟩⟩
  constructor
  · rintro ⟨Y,m,h⟩
    obtain ⟨V,y⟩ := picked_both pairs m
    have r := (List.perm_ext_iff_of_nodup (c.build.distinct m)
      (legs_nodup (layout τ).pair (nodup_toList _) V)).mpr y
    exact ⟨_,(law _ _ m r).mp h⟩
  · rintro ⟨K,h⟩
    obtain ⟨Y,m,r⟩ := c.build.ordered (cycles_both pairs _)
      (legs_nodup (layout τ).pair (nodup_toList _) (J ∆ K))
      (Aligned.real ⟨area,cycles_both pairs⟩ _)
    exact ⟨Y,m,(law _ _ m r).mpr (by rw [symmDiff_symmDiff_cancel_left];exact h)⟩

/-! D.3. The word returned by simultaneous restoration has whole pairs and no singleton axes. Translate its price and orientation back to original pair labels. -/
section
open NR53.Branched.Rescan.Period Recovery.Extract
variable {U G₀ : Type} [Fintype U] {W : Family F (Fin n) U}
  {R : Hubs W G₀} {c : Cabinet F} {P : G₀ → FamilyOut F (Fin n)}
  {S₀ : Set G₀} {Z : Finset (Fin n)} {g₀ : Fin n → Prop}
variable {γ' : ℤ} {V₂ : Selection p}

theorem restored_word (pairs : α.Pairs (eitherWay τ))
    (c₀ : Replacement α Ω π σ p₀ s γ ξ Q₀ A₀ u Z₀ q t P₀ A₁ B₀ E₀ X) :
    ∃ V, Z₀.Perm ((layout τ).order V) := by
  obtain ⟨Y,m,r⟩ := c₀.build.ordered c₀.pairs c₀.link.nodup c₀.link.subset
  obtain ⟨V,f⟩ := picked_both pairs m
  exact ⟨V,r.symm.trans ((List.perm_ext_iff_of_nodup (c₀.build.distinct m)
    (legs_nodup (layout τ).pair (nodup_toList _) V)).mpr f)⟩

theorem restored_domain (h : Z₀.Perm ((layout τ).order V)) :
    {i | i ∈ Z₀} = (layout τ).domain V S := by
  ext i
  change i ∈ Z₀ ↔ i ∈ (layout τ).order V ++ (layout τ).cuts S
  simp [h.mem_iff,(layout τ).single]

theorem restored_rates (r : Rates (layout τ) J w L π)
    (h : Z₀.Perm ((layout τ).order V)) :
    Rates (layout τ) (J ∆ V) w L (twist Z₀ π) := by
  have e : twist Z₀ π = twist ((layout τ).used V S) π := by
    funext i
    have a : i ∈ Z₀ ↔ i ∈ (layout τ).used V S := Set.ext_iff.mp (restored_domain h) i
    simp only [twist,a]
  rw [e]
  exact r.pivot V (Finset.Subset.refl S)

theorem restored_values
    (outside : ∀ i : ↥S, p₀ ((layout τ).unit i) = π ((layout τ).unit i))
    (h : Z₀.Perm ((layout τ).order V)) (i : ↥S) :
    p₀ ((layout τ).unit i) = twist Z₀ π ((layout τ).unit i) := by
  have n : (layout τ).unit i ∉ Z₀ := by
    rw [h.mem_iff,(layout τ).real]
    rintro ⟨j,_,b,e⟩
    exact (layout τ).apart _ _ e.symm
  rw [twist,ite_eq_right n,outside]

end

end

end NR53.Branched.Restart
