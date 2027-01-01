import FastLDMI.Audit.History.Potential
import FastLDMI.Canopy.Main

/-! # The exported prices and tree, including the extra parity edge -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Unroll Arbor Harvest Numeric
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} {X : Store (Axes T I) K}
  {x y : Stripe (Axes T I) K} {L M : Mat (Axes T I) K}
  {t : Event (Axes T I) K}

variable [DecidableEq W] (d : Slot W k) (w : Unroll.Path (plant S) U s)
    (C : Mat (Axes W I) K) (top : w.x k = stripe X)
    {F : ℕ} (fee : ∀ i, S.fee i ≤ (F : ℤ))

theorem edges :
    (roof d w C).tree.lengthSum = 1 + future s 0 := by
  let z := plot d (paint w) s
  change (∑ e ∈ insert d.odd (univ.image d.key), z.tree.len e) = _
  have g : d.odd ∉ univ.image d.key := by simp
  rw [sum_insert g,sum_image d.injective.injOn]
  have u : z.tree.len d.odd = 1 := z.root_span
  have l (a : Fin k) : z.tree.len (d.key a) = (s a).len.toNat := z.point_span a
  simp only [future,Nat.zero_le,if_true,u,l]

include top fee in
theorem prices (j : Axes W I) :
    |(roof d w C).q j| ≤ 2 * (F : ℤ) + debt X + future s 0 := by
  rcases j with h | i
  · cases e : d.decode h with
    | none =>
      change |price d s (w.x 0).q (inl h)| ≤ _
      rw [price,e]
      simp only [abs_zero]
      omega
    | some a =>
      rw [← (d.lookup ..).mp e,upper_price]
      have n := (w.step a).ordinary _ (w.step a).hub
      cases g : (s a).hub with
      | inl t => rw [g] at n; exact (n rfl).elim
      | inr i => exact all_stages d w C top fee i _ a.isLt
  exact all_stages d w C top fee i 0 (Nat.zero_le _)

/-- A verified size bound for an exported canopy. The history parameter
is the largest negative ordinary root price in the actual input store. -/
structure Recovered (S : Chart T I K) (F : ℕ) (X : Store (Axes T I) K)
    (P : Entry.Canopy W I K) : Prop where
  exactCost : 2 * ((P.tree.lengthSum : ℤ) - 1) ≤
    ∑ i : I, (2*S.fee i - pairSum X.q i)
  length : P.tree.lengthSum ≤ 1 + budget (Fintype.card I) F (debt X)
  prices : ∀ i, |P.q i| ≤ 2 * (F : ℤ) + debt X + budget (Fintype.card I) F (debt X)
  visible : ∀ j : I ⊕ I, |X.q (inr j)| ≤ 2 * (F : ℤ) + debt X

include top fee in
theorem recovered : Recovered S F X (roof d w C) := by
  have z := edges d w C
  have u := total d w C top fee
  refine ⟨?_,by omega,fun i => ?_,exposed d w C top fee⟩
  · rw [z,Nat.cast_add,Nat.cast_one,add_comm,add_sub_cancel_right]
    exact deficit d w C top
  have p := prices d w C top fee i
  omega

end FastLDMI.Audit.History
