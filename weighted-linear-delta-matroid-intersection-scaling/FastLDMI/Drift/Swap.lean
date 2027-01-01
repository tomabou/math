import FastLDMI.Drift.Cards

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


theorem rename (k : s.hub i = h) (y : s.hub h = h)
    (b : Bool) :
    low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (inl b) (top i)) l ↔
    low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (inl b) (top h)) l := by
  let σ := Equiv.swap (top i) (top h)
  have same (v : Points V) : Port.pack s.hub (σ v) = Port.pack s.hub v := by
    by_cases r : v = top i
    · rw [r,Equiv.swap_apply_left];exact congrArg inr (y.trans k.symm)
    by_cases t : v = top h
    · rw [t,Equiv.swap_apply_right];exact congrArg inr (k.trans y.symm)
    rw [Equiv.swap_apply_of_ne_of_ne r t]
  rw [Port.pack_probes]
  unfold low
  refine exists_congr fun d => and_congr_right fun j => and_congr_right fun _ => ?_
  have m : (pool Bool d).image σ = pool Bool d := by
    refine (image_congr (g:=id) ?_).trans image_id
    intro v u
    exact Equiv.swap_apply_of_ne_of_ne
      (fun t => outside.mp (j ((in_pool _).1.mp (t ▸ u))) k)
      (fun t => outside.mp (j ((in_pool _).1.mp (t ▸ u))) y)
  have u : (Even.pair ∅ (inl b) (top i) ∪ pool Bool d).image σ =
      Even.pair ∅ (inl b) (top h) ∪ pool Bool d := by
    rw [image_union,m,Even.pair,Even.pair,image_insert,image_insert,image_empty,
      Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by simp [top]) (by simp [top])]
  rw [←u]
  exact (reg_image σ.injective (fun _ _ _ _ => by simp only [same])).symm

theorem shift (fix : ∀ i, s.hub (s.hub i) = s.hub i)
    (y : s.hub h = h) (j : x h = g h) (k : ∀ i ∈ other s h, x i = g i) :
    G s B h x l ↔ G s B h g l := by
  unfold G low
  refine exists_congr fun d => and_congr_right fun e => and_congr_right fun _ => reg_congr ?_
  have same (i : V ⊕ V) (u : inr i ∈ Even.pair ∅ (prb V) (top h) ∪ pool Bool d) :
      x (pointer s.hub i) = g (pointer s.hub i) := by
    rcases mem_union.mp u with u|u
    · simp [Even.pair,prb,top] at u;subst i;simpa [pointer,y] using j
    exact k _ (is_side e u fix)
  rintro (i|i) v (i'|i') m
  · rfl
  · simp [Even.pair,pool,prb,top] at v;subst i;exact same i' m
  · simp [Even.pair,pool,prb,top] at m;subst i';exact congrArg Neg.neg (same _ v)
  rfl


end
end FastLDMI.Drift
