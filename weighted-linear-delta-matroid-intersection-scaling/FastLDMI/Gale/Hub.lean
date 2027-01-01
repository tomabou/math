import FastLDMI.Gale.Pair

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

variable {F : I → Site V K} {U W : Finset I}
    {l j₀ k₀ : I} {p m : V}
open Star

theorem hub_silent (c : Calm h B s) (p : V) :
    ¬sees h B s (unitVec K p) (B p) := by
  rintro ⟨t,n,m,y⟩
  by_cases g : p ∈ t
  · have b := c.broken n m (nonempty_of_test y)
    exact (b.signal _ _).mp y ((b.flat _).1.2 _ g)
  have z (i) (x : i ∈ t) : unitVec K p i = 0 := by
    rw [delta,if_neg (by intro e;exact g (e ▸ x))]
  exact one_ne_zero (y 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i x => by simp [z i x])).2.1

theorem pair_seen (c : Calm h B s) (k : p ∈ s) (u : h p = p)
    (q : h i = p) (e : i ≠ p) (y : B p i = 0) :
    sees h B s (unitVec K p) (unitVec K i) := by
  have m := inPair c.fix q e
  have n : ({p,i} : Finset V) ⊆ s :=
    insert_subset k (singleton_subset_iff.mpr (c.whole _ k _ (q.trans u.symm)))
  refine ⟨_,n,m,(pairTwin (c.broken n m (by simp)) e.symm y).rep _ _ |>.mpr ?_⟩
  simp [wedge,e,e.symm]

namespace View
variable (v : View h B s (unitVec K p) F U) (n : l ∈ U) (key : p ∈ (F l).zone)
include v n key

theorem center : (F l).pivot = p := by
  by_contra m
  have g := v.source _ n _ key
  simp [Ne.symm m] at g

theorem normal (a : j ∈ (F l).zone) : (F l).normal j = unitVec K p j := by
  have e := v.source _ n j a
  rwa [v.center n key,show unitVec K p p = 1 by simp,one_mul,eq_comm] at e

theorem quiet (a : j ∈ (F l).zone) : B p j = 0 := by
  rw [v.silent (hub_silent v.calm _) n _ a,v.center n key,v.calm.alt.diag,zero_mul]

theorem to_other (m : j₀ ∈ U) (d : j₀ ≠ l) (a : (F j₀).inside x)
    (y : i ∈ (F l).zone) : (B *ᵥ x) i = 0 := by
  have b : (B *ᵥ x) p = 0 := (v.silent (hub_silent v.calm _) m).silent a
  rw [v.orth j₀ m _ n d _ a _ y,v.center n key,b,zero_mul]

theorem to_dark (z : i ∈ s) (a : dark F U i)
    (y : j ∈ (F l).zone) (e : j ≠ p) : B i j = 0 := by
  have r : (F l).inside (unitVec K j) :=
    ⟨unit_supp _ y,by simp [v.normal n key y,e.symm]⟩
  have b := v.vanish i z a _ n _ r
  change B i ⬝ᵥ unitVec K j = _ at b
  simpa using b

end View


end
end FastLDMI.Gale
