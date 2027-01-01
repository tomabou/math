import FastLDMI.Canopy.High

/-!
# The price of a branch is visible in ordinary pairs

Every fold leaves all pair sums unchanged or decreases them. The
split witness gives a pair other than the pair of the hub. Both
coordinates of that pair pay the length. The argument applies to
arbitrary legal unroll paths, including nested branches.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Unroll Arbor Harvest Numeric
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} {X : Store (Axes T I) K}
  {x y : Stripe (Axes T I) K} {L M : Mat (Axes T I) K}
  {t : Event (Axes T I) K}

theorem other (a : Step (plant S) U x L t y M) :
    ∃ i, i ∈ t.scope ∧ x.m i ≠ x.m t.hub := by
  cases a with
  | @branch _ _ h l f b _ c o =>
    obtain ⟨i,v,p⟩ := o.branch.split
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩,by
      simpa only [opening,emit,if_pos v,if_pos o.fixed] using p⟩

omit [Fintype T] [Fintype I] in
theorem partners (a : Unroll.Valid (plant S) U x L) (i : I) :
    x.m (inr (inl i)) = x.m (inr (inr i)) :=
  by
    let z : Axes T I := inr (inl i)
    change x.m z = x.m ((plant S).mate z)
    symm
    have v := a.real z
    generalize x.nodes (x.m z) = f at v
    cases v with
    | point b =>
      have h := (b.singleton z).mp rfl
      exact congrArg _ ((congrArg _ h).trans (b.fixed.trans h.symm))
    | pair b => exact b.mate (show group x z z from rfl)
    | fork b _ => exact b.low.mate (show group x z z from rfl)

theorem drop (a : Step (plant S) U x L t y M) (v : Unroll.Valid (plant S) U x L)
    (i : I) :
    pairSum y.q i ≤ pairSum x.q i := by
  have h := a.closed (partners v i)
  have l := a.length
  unfold pairSum
  rw [a.price,a.price]
  simp only [h]
  by_cases m : (inr (inl i) : Axes T I) = t.hub
  · have n : (inr (inr i) : Axes T I) ≠ t.hub := by simp [← m]
    simp only [if_pos m,if_neg n]
    split <;> omega
  simp only [if_neg m]
  split_ifs <;> omega

theorem twice (a : Step (plant S) U x L t y M) (v : Unroll.Valid (plant S) U x L) :
    ∃ i, pairSum y.q i + 2 * (t.len.toNat : ℤ) = pairSum x.q i := by
  obtain ⟨j,u,neq⟩ := other a
  have witness (i : I)
      (h : x.m (inr (inl i)) = x.m j) :
      pairSum y.q i + 2 * (t.len.toNat : ℤ) = pairSum x.q i := by
    have g := (partners v i).symm.trans h
    have lf : (inr (inl i) : Axes T I) ≠ t.hub :=
      fun e => neq (h.symm.trans (congrArg _ e))
    have rt : (inr (inr i) : Axes T I) ≠ t.hub :=
      fun e => neq (g.symm.trans (congrArg _ e))
    have l := a.length
    unfold pairSum
    rw [a.price,a.price,if_pos ((a.closed h).mpr u),if_pos ((a.closed g).mpr u),
      if_neg lf,if_neg rt]
    omega
  rcases j with p | (i|i)
  · exact (a.ordinary _ u rfl).elim
  · exact ⟨i,witness i rfl⟩
  exact ⟨i,witness i (partners v i)⟩

theorem paid (a : Step (plant S) U x L t y M) (v : Unroll.Valid (plant S) U x L) :
    2 * (t.len.toNat : ℤ) ≤
      (∑ i : I, pairSum x.q i) - ∑ i : I, pairSum y.q i := by
  obtain ⟨i,h⟩ := twice a v
  rw [← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun j => pairSum x.q j - pairSum y.q j)
    (fun j _ => sub_nonneg.mpr (drop a v j)) (mem_univ i))
  dsimp only
  omega

end FastLDMI.Audit.History
