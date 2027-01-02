import NR15.Root.MdPop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff Classical
namespace Brief
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


/-! During a partial clock the singleton prices can be odd. Only
the prices of actual pairs have the prescribed parity. -/
def PairRates (a : Layout p S n) (J : Selection p) (w : Fin p → ℤ) (π : Fin n → ℤ) :=
  ∀ i, π (a.leg (i,false)) + π (a.leg (i,true)) = pairFee J w i

theorem PairRates.value (d : PairRates a J w π)
    (e : X.Perm (a.order V₀)) :
    weight π X = 2*(cost w (J ∆ V₀) - cost w J) := by
  have t (l : List (Fin p)) : weight π (Spin.legs a.leg V₀ l) =
      (l.map (fun i => if i ∈ V₀ then pairFee J w i else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases u : i ∈ V₀
      · have m : π (a.leg (i,false)) + π (a.leg (i,true)) = pairFee J w i := d i
        rw [Spin.legs,ite_eq_left u,weight_cons,weight_cons,← add_assoc,m,ih,
          List.map_cons,List.sum_cons,ite_eq_left u]
      · simp [Spin.legs,u,ih]
  refine (List.Perm.sum_eq (e.map π)).trans ?_
  change weight π (a.order V₀) = _
  rw [Layout.order,t,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,← sum_filter]
  simpa using (fee_sum (J:=J) (w:=w) V₀)


theorem PairRates.pivot (q : PairRates a J w π) (V : Selection p) :
    PairRates a (J ∆ V) w (twist (a.used V S) π) := by
  intro i
  rw [← fee_reversed,← show (fun i => π (a.leg (i,false)) + π (a.leg (i,true))) =
     pairFee J w from funext q]
  exact a.twist_fee _ _ _ _

def total (w : Fin p → ℤ) (J : Selection p) (δ : ℤ) := 2*cost w J + δ

theorem PairRates.balance (q : PairRates a J w η) {δ' : ℤ}
    (m : weight π Y = δ' - δ + weight η (a.used V₀ S)) :
    total w (J ∆ V₀) δ' = total w J δ + weight π Y := by
  have e : a.cuts S = [] := by
    by_contra h
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨j,n,_⟩ := a.single.mp m
    exact n j.property
  rw [Layout.used,e,List.append_nil,q.value (List.Perm.refl _)] at m
  unfold total
  omega

def realized (A : Mat F r p) (w : Fin p → ℤ) (T : Selection r) (b : ℤ) :=
  ∃ K, Completed A K T ∧ 2*cost w K = b

variable {T₁ : Selection r}
theorem equality
    (pairs : β.Pairs (mates a)) (space : Branched.Aligned a β)
    (b : Built r₀ β π τ χ Q A₀) (prices : PairRates a J w π)
    (basis : BaseForm A J S a (Spin.physical H)) (sub : T₁ ⊆ S) :
    (∃ Y, Pick β Y ∧ weight π Y = -(∑ i ∈ a.removed T₁, τ i) ∧
      vac (H.C (fixedAxes F (a.removed T₁) * term F Y.reverse)) ≠ 0) ↔
      realized A w T₁ (total w J 0 - ∑ i ∈ a.removed T₁, τ i) := by
  have law (V : Selection p) (Y : List (Fin n)) (m : Pick β Y)
      (r : Y.Perm (a.order V)) :
      (weight π Y = -(∑ i ∈ a.removed T₁, τ i) ∧
        vac (H.C (fixedAxes F (a.removed T₁) * term F Y.reverse)) ≠ 0) ↔
          Completed A (J ∆ V) T₁ ∧ 2*cost w (J ∆ V) = total w J 0 - ∑ i ∈ a.removed T₁, τ i := by
    rw [prices.value r,local_test space b m r,basis.test V T₁ sub,and_comm,total]
    exact and_congr_right (fun _ => by omega)
  constructor
  · rintro ⟨Y,m,h⟩
    obtain ⟨V,y⟩ := pair_labels pairs m
    have r := (List.perm_ext_iff_of_nodup (b.distinct m)
      (legs_nodup a.pair (nodup_toList _) V)).mpr y
    exact ⟨_,(law _ _ m r).mp h⟩
  · rintro ⟨K,h⟩
    obtain ⟨Y,m,r⟩ := b.ordered (space.closed _)
      (legs_nodup a.pair (nodup_toList _) (J ∆ K))
      (space.real _)
    exact ⟨Y,m,(law _ _ m r).mpr (by rw [symmDiff_symmDiff_cancel_left];exact h)⟩

theorem ground (space : Space a c) (e : Entire c)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀) (leg : Legal τ χ M)
    (prices : PairRates a J w π)
    (rep : Branched.Represents A J S a (scalarRow (forestForm M A₀)))
    (sub : T₁ ⊆ S) :
    Possible Q τ M (a.removed T₁) ↔ realized A w T₁ (total w J 0 - ∑ i ∈ a.removed T₁, τ i) := by
  have basis := rep.vacuum.mp (show vac ((forestForm M A₀).C 1) ≠ 0 by simp)
  rw [possible_open b leg (fun i h => space.out _ i (mem_toList.mpr h))]
  simp_rw [picking e]
  exact equality space.pairs space.aligned (ordinary b e) prices (rep.canonical basis) sub

end Brief
end NR53.Wedge.Spin.Deferred.Nested
