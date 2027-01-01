import FastLDMI.DTree.Merge

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

/-! # Returning to the order of the materialized product -/

theorem map_regularity (z : Route.Locus policy J) (σ : V ≃ Fin m) (B : Matrix V V K)
    (D : Finset V) :
    Shows (slide B * (pulled z σ le_rfl id * graph D 0)) ∅ ↔
      Shows (Route.rootmap z σ B * graph (D.image σ) 0) ∅ := by
  let e := σ.sumCongr σ
  have h : (graph (D.image σ) (0 : Matrix (Fin m) (Fin m) K)).submatrix e σ = graph D 0 := by
    ext i j
    cases i <;> simp [graph,stack,put,e,σ.injective.eq_iff,one_apply]
  have u : (slide (Stream.root σ B)).submatrix e e = slide B := by
    ext i j
    cases i <;> cases j <;> simp [slide,Stream.root,e,σ.injective.eq_iff,one_apply]
  have g : (Route.rootmap z σ B * graph (D.image σ) 0).submatrix e σ =
      slide B * (pulled z σ le_rfl id * graph D 0) := by
    rw [Route.rootmap,Matrix.mul_assoc,submatrix_mul _ _ _ _ _ e.bijective,u,
      submatrix_mul _ _ _ _ _ e.bijective,h]
    rfl
  rw [Shows,Shows,← g]
  have f : ∀ R : Rep (Fin m) K, upper ∅ (R.submatrix e σ) = (upper ∅ R).submatrix σ σ := by
    intro R
    ext i j
    simp [upper,Polar.spot,e]
  rw [f,det_submatrix_equiv_self]

theorem map_cost (z : Route.Locus policy J) (σ : V ≃ Fin m) (D : Finset V) :
    cost (z.prices σ 0) (D.image σ) = cost (z.stage 0).q D := by
  rw [cost,cost,sum_image σ.injective.injOn]
  simp [Route.Track.prices]

theorem realize {R : Rep V K} (a : Alt B) (b : Respects (-(z.stage k).q) (z.stage k).q B)
    (p : Faced z σ le_rfl id D R)
    (d : Shows (slide (tight (z.stage k).q B) * R) ∅) :
    Shows (Route.rootmap z σ B * graph (D.image σ) 0) ∅ ∧
      cost (z.prices σ 0) (D.image σ) ≤ Route.debits J k := by
  have q := p.2.map (slide_preserves a b)
  rw [lead_slide] at q
  obtain ⟨v,y⟩ := (q.test _).mp d
  rw [score_eq,amount,debts_total J k le_rfl] at y
  change 2 * _ - (∑ i, (z.stage k).q i) =
    2 * (cost (z.stage 0).q D - _) - (∑ i, (z.stage k).q i) at y
  rw [show cost ((z.stage k).q ∘ id) ∅ = 0 from sum_empty] at y
  rw [map_cost z σ D]
  exact ⟨(map_regularity z σ B D).mp v,by omega⟩

end Root

end
end FastLDMI.DTree
