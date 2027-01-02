import NR53.SweepBasis

/-! P.1.2. An intermediate exact certificate can have more than the
allowed number of auxiliary columns. A sweep followed by combining
parallel cuts returns another exact certificate. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset CrossInverse Neat
variable {F : Type} [Field F] {r p h k e : ℕ}
  {L : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
  {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
  {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h} {ρ : Fin e → Fin e}

structure Sheet (L : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (A : Mat F (r+h+h) (p+h)) (D : Prices (r+h+h) e) : Prop where
  basis : CompletePairs L J
  extension : Extension L A
  neat : Neat A
  weak : Weak A (Extra.pay h (fun i => 2*w i)) D
  attained : Weak.lower D = 2*cost w J
  nest : D.Nested
  coherent : Coherent D univ

structure Compact (L : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (A : Mat F (r+h+h) (p+h)) (D : Prices (r+h+h) e) : Prop
    extends Sheet L w J A D where
  simple : D.Simple univ
  clear : D.face (required A) = 0

theorem Compact.stamp (s : Compact L w J A D) (sz : 2*h ≤ 5*r) :
    Stamp L w J A D := ⟨s.basis,s.extension,s.weak,s.attained,sz⟩

theorem Compact.cleared (s : Compact L w J A D) :
    Cleared A (Extra.pay h (fun i => 2*w i)) D (Extra.encode J univ)
      (tailSet (r+h) h) (tailSet p h) := by
  apply s.neat.cleared s.weak ((s.extension _ _).mpr ⟨s.basis,rfl⟩) _ s.clear
  rw [s.attained,Extra.pay_sum,cost,cost,mul_sum]

namespace Sweep
variable (s : Sweep A D B f g)
include s

theorem weak (w : Fin p → ℤ) (t : Weak A (Extra.pay h w) D)
    (res : D.Respects (retained B) ρ) :
    Weak (swept A D B f g) (Extra.pay k w) ((D.fold ρ).reindex (glue f g)) := by
  have odd := s.cross.odd s.loc s.neat.bipartite t.odd
  refine ⟨Prices.reindex_odd (res.odd odd) s.all,?_⟩
  intro i x y nz
  rw [Prices.reindex_dist,res.metric (s.all.member _) (s.all.member _)]
  have pay : Extra.pay k w i = Extra.pay h w (glue id g i) := by
    induction i using Fin.addCases <;> simp
  rw [pay]
  exact (t.transform (s.loc.tri_project s.cross)).localBound _ _ _ nz

theorem exactCost (ρ : Fin e → Fin e) :
    Weak.lower ((D.fold ρ).reindex (glue f g)) = Weak.lower D := by
  rw [Weak.lower,Prices.reindex_cost _ s.all]
  change cost D.price (retained B) + (D.fold ρ).total = _
  rw [s.cross.price s.loc s.neat.bipartite,Prices.fold_total]
  rfl

theorem update (a : Sheet L w J A D) (res : D.Respects (retained B) ρ)
    (simple : (D.fold ρ).Simple (retained B)) :
    Compact L w J (swept A D B f g) ((D.fold ρ).reindex (glue f g)) := by
  refine ⟨⟨a.basis,s.extension a.extension,s.neat_out,s.weak _ a.weak res,
    (s.exactCost ρ).trans a.attained,(a.nest.folded ρ).reindex _,
    Prices.reindex_coherent ?_ s.all⟩,simple.reindex s.all,s.done ρ⟩
  exact res.coherent (a.coherent.restrict (subset_univ _))
end Sweep
end NR53
