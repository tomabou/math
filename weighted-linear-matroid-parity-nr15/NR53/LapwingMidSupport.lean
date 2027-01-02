import NR53.DunlinRecoverReady
import NR53.PortPair

/-! The cost of a word of real pairs does not require any parity assumption on the singleton prices. -/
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
variable {b₀ : ℤ} {L' : Prices r h} {i₀ j₀ : ↥S}

def PairRates (a : Layout p S n) (J : Selection p) (w : Fin p → ℤ) (π : Fin n → ℤ) :=
  ∀ i, π (a.leg (i,false)) + π (a.leg (i,true)) = pairFee J w i

theorem PairRates.value (d : PairRates (layout τ) J w π)
    (e : X.Perm ((layout τ).order V)) :
    weight π X = 2*(cost w (J ∆ V) - cost w J) := by
  let a := layout τ
  have t (l : List (Fin p)) : weight π (Spin.legs a.leg V l) =
      (l.map (fun i => if i ∈ V then pairFee J w i else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases u : i ∈ V
      · have m : π (a.leg (i,false)) + π (a.leg (i,true)) = pairFee J w i := d i
        rw [Spin.legs,ite_eq_left u,weight_cons,weight_cons,← add_assoc,m,ih,
          List.map_cons,List.sum_cons,ite_eq_left u]
      · simp [Spin.legs,u,ih]
  refine (List.Perm.sum_eq (e.map π)).trans ?_
  change weight π (a.order V) = _
  rw [Layout.order,t,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,← sum_filter]
  simpa using (fee_sum (J:=J) (w:=w) V)

theorem PairRates.restored (r : PairRates (layout τ) J w π)
    (h₀ : Z₀.Perm ((layout τ).order V)) :
    PairRates (layout τ) (J ∆ V) w (twist Z₀ π) := by
  have e : twist Z₀ π = twist ((layout τ).used V S) π := by
    funext i
    have a : i ∈ Z₀ ↔ i ∈ (layout τ).used V S := Set.ext_iff.mp (restored_domain h₀) i
    simp only [twist,a]
  rw [e]
  intro i
  rw [← fee_reversed,← show (fun i =>
    π ((layout τ).leg (i,false)) + π ((layout τ).leg (i,true))) = pairFee J w from funext r]
  exact (layout τ).twist_fee _ _ _ i

/-! Translate any zero-grade two-terminal test into an actual completed basis with its exact cost, even between integral numerical times. -/
theorem PairRates.contact
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (leg : Legal p₀ s D₀)
    (w₀ : Replacement α Ω π σ p₀ s γ ξ Q₀ A₀ u Z₀ q t P₀ A₁ B₀ E₀ X)
    (a : Restored α Ω π σ p₀ γ ξ D₀ A₀ Z₀ q H)
    (rates : PairRates (layout τ) J w (twist Z₀ π))
    (basis : BaseForm A J S (layout τ) (physical H))
    (sub : T ⊆ S)
    (pays : ∃ y ∈ tightSet Q₀,
      testAxes (exactForm p₀ D₀) ((layout τ).removed T) y ≠ 0) :
    ∃ J', Completed A J' T ∧
      2 * (cost w J' - cost w J) = -(∑ i ∈ (layout τ).removed T, p₀ i) := by
  have sep : ∀ i ∈ (layout τ).removed T, i ∉ α.zone :=
    fun i h => Aligned.separate ⟨area,cycles_both pairs⟩ T i (mem_toList.mpr h)
  obtain ⟨Y,m,h,nz⟩ := (w₀.support leg a sep).mp pays
  obtain ⟨V,y⟩ := picked_both pairs m
  have e := (List.perm_ext_iff_of_nodup (w₀.build.distinct m)
    (legs_nodup (layout τ).pair (nodup_toList _) V)).mpr y
  exact ⟨_,(basis.test V T sub).mp ((physical_test pairs area w₀.build m e T).mp nz),
    (rates.value e).symm.trans h⟩

theorem paid_value
    (pairs : α.Pairs (eitherWay τ)) (area : α.zone = realm τ)
    (valid : Deferred.Ready α Ω π σ p₀ s γ ξ Q₀ A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p₀ s D₀)
    (rates : PairRates (layout τ) J w π)
    (rep : Branched.Represents A J S (layout τ) ((scalarRow D₀).comp A₀.toLinearMap))
    (sub : T ⊆ S) (pays : ∃ y ∈ tightSet Q₀,
      testAxes (exactForm p₀ D₀) ((layout τ).removed T) y ≠ 0) :
    ∃ J', Completed A J' T ∧
      2 * (cost w J' - cost w J) = γ - ∑ i ∈ (layout τ).removed T, p₀ i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c₀,z⟩ := valid.complete o base a leg
  obtain ⟨V,h⟩ := restored_word pairs c₀
  obtain ⟨K,r,f⟩ := PairRates.contact pairs area leg c₀ z (rates.restored h)
    (restored_form h rep z) sub pays
  have eq := z.price.symm.trans (rates.value h)
  exact ⟨K,r,by omega⟩

/-! A terminal price strictly above its next feasible value excludes a tight two-terminal test. This also treats odd physical prices. -/
def SupportedAt (τ : Reprice.Task (Ordinary.Name p S) n)
    (P : G₀ → FamilyOut F (Fin n)) (R : Hubs W G₀) (g : Fin n → Prop)
    (q : Fin n → ℤ) (A : Mat F r p) (w : Fin p → ℤ) (K : Selection p) :=
  ∀ T, T ⊆ S →
    payable P (others R g) (matrixForm W.form) ((layout τ).removed T)
      (-(∑ i ∈ (layout τ).removed T, q i)) →
    ∃ J, Completed A J T ∧
      2 * (cost w J - cost w K) = -(∑ i ∈ (layout τ).removed T, q i)

theorem SupportedAt.separated
    (a : SupportedAt τ P R g₀ q A w K)
    (ok : Feasible A w L K S)
    (h : ∀ i : ↥S, -(2 * L.price i.val) < q (Units τ i))
    (e : i₀ ≠ j₀) :
    ¬ payable P (others R g₀) (matrixForm W.form) {Units τ i₀,Units τ j₀}
      (-(q (Units τ i₀) + q (Units τ j₀))) := by
  intro u
  let T := S \ {i₀.val,j₀.val}
  have sub : T ⊆ S := sdiff_subset
  have z : S \ T = {i₀.val,j₀.val} := by
    have v := i₀.property
    have y := j₀.property
    ext k
    simp [T]
  have d : (layout τ).removed T = {Units τ i₀,Units τ j₀} := by
    rw [← cuts,Branched.two_axes z,mate_gate,mate_gate]
  have ne : Units τ i₀ ≠ Units τ j₀ := fun v => e (unit_inj τ v)
  have ne' : i₀.val ≠ j₀.val := fun v => e (Subtype.ext v)
  have p := a T sub
  rw [d,sum_pair ne] at p
  obtain ⟨J,j,k⟩ := p u
  have b := (L.nonneg S T).trans (ok.lower _ _ sub j)
  rw [slack_formula sub,z,show cost L.price {i₀.val,j₀.val} = L.price i₀.val + L.price j₀.val
    from sum_pair ne'] at b
  have x := h i₀
  have y := h j₀
  omega

theorem SupportedAt.no_gate
    (a : SupportedAt τ P R g₀ q A w K)
    (ok : Feasible A w L K S)
    (h : ∀ i : ↥S, -(2 * L.price i.val) < q (Units τ i))
    (v : Auxiliary R P g₀ f q s)
    (ag : ∀ i, g₀ i ↔ dummyRow τ i)
    (mk : ∀ j, f (gate τ j) = Units τ j)
    (free : ∀ i, g₀ i → b₀ + q i = 0)
    (k : g₀ i) : ¬ fees R P (axis F i) (-2*b₀) := by
  intro z
  obtain ⟨j,t,e,d,nz,eq⟩ := (v.tariff k).mp z
  have p := free i k
  have r := free j t
  obtain ⟨i,rfl⟩ := (ag _).mp k
  obtain ⟨j,rfl⟩ := (ag _).mp t
  rw [duty,duty,mk,mk] at eq
  rw [mk,mk] at nz
  have val : d = -(q (Units τ i) + q (Units τ j)) := by omega
  rw [val] at nz
  exact a.separated ok h (fun c => e (congrArg (gate τ) c)) nz

end NR53.Branched.Restart
