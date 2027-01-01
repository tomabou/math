import FastLDMI.Tier.Rewrite.Local

/-! # Reconstructing an entire local sheet -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}


structure Retained (C : V → Prop) (x : Bed V K) (u : Store V K)
    (M : Polar.Change V K) : Prop where
  same : ∀ i j, C i → C j → (u.m i = u.m j ↔ x.m i = x.m j)
  block : ∀ i j, C (slot i) → C (slot j) → M i j ≠ 0 → x.m (slot i) = x.m (slot j)
  price : ∀ i j, C i → C j → u.B i j ≠ 0 → -u.q i ≤ u.q j
  skew : ∀ i j, C i → C j → u.B i j = -u.B j i
  diag : ∀ i, C i → u.B i i = 0
  border : ∀ i j, C i → C j → u.B i j ≠ 0 → x.m i ≠ x.m j

structure Arrayed (S : Selection V K) (C : V → Prop) (P : Book V K)
    (x : Bed V K) (Y : Bin V K) (u : Store V K) (M : Polar.Change V K)
    (o : V → ℤ) : Prop where
  together : S.Together C
  balance : Balanced S C P o x.q u.q
  cache : Cache (S.updated o) Y C u M

namespace Retained
variable (r : Retained C x u M)
include r
omit [Fintype V]

theorem distinct (s : C h) (d : C b) (a : ∃ i, C i ∧ x.m i ≠ x.m h) :
    ∃ i, C i ∧ u.m i ≠ u.m b := by
  by_cases g : u.m h = u.m b
  · obtain ⟨i,c,n⟩ := a
    exact ⟨i,c,fun y => n ((r.same i h c s).mp (y.trans g.symm))⟩
  exact ⟨_,s,g⟩

theorem exact_region (b : C i) :
    region C u.m (u.m i) = region C x.m (x.m i) := by
  ext j
  exact and_congr_right fun n => r.same j i n b

theorem arrayed (z : Sheet P C x A)
    (h : ∀ i, C i → Back S (region C x.m (x.m i)) P x.q Y (u.m i) u.q M
      (u.nodes (u.m i))) : ∃ o, Arrayed S C P x Y u M o := by
  obtain ⟨o,g⟩ := glue z (fun i e => (r.same _ _ (z.internal e) e).mpr (z.fixed i e)) h
  have v (i : V) (e : C i) :
      Stored (S.updated o) Y (region C u.m (u.m i)) (u.m i) u.q M (u.nodes (u.m i)) := by
    rw [r.exact_region e]
    exact (g i e).stored
  refine ⟨o,fun i e => (g i e).together i ⟨e,rfl⟩,
    Balanced.glue z (fun i e => (g i e).balance),⟨⟨?_,fun i e => (v i e).face,?_,
      r.price,r.skew,r.diag,?_⟩,v⟩⟩
  · exact fun i e => (v i e).face.center.2
  · exact fun i j a b n => (r.same _ _ a b).mpr (r.block i j a b n)
  exact fun i j a b n y => r.border _ _ a b n ((r.same i j a b).mp y)

end Retained

end
end FastLDMI.Tier.Rewrite
