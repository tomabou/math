import FastLDMI.Canopy.Pointer
import FastLDMI.Ground.Small

/-! # Initial upper prices and all sites after removing the old terminals -/
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}

def price (d : Slot W k) (s : Fin k → Event (Axes T I) K) (r : Axes T I → ℤ) :
    Axes W I → ℤ
  | inr i => r (inr i)
  | inl h => match d.decode h with
    | some a => (s a).low.q (s a).hub + (s a).len
    | none => 0

def produce (d : Slot W k) (s : Fin k → Event (Axes T I) K) (r q : Axes T I → ℤ)
    (C : Mat (Axes W I) K) : Canopy W I K :=
  ⟨(plot d q s).tree,fun i => location d q s 0 (inr (inl i)),C,coeff d s,price d s r⟩

variable (C : Mat (Axes W I) K)
abbrev roof := produce d s (w.x 0).q (paint w) C

theorem pair_eq (i : I) : (w.x 0).m (inr (inr i)) = (w.x 0).m (inr (inl i)) :=
  (Ground.small (w.valid 0) w.bottom).inside (inr (inl i))

theorem placed (i : I) : (roof d w C).site i ∈ (roof d w C).tree.verts := d.resolve_in _ _

theorem site (i : I ⊕ I) :
    (roof d w C).atHigh (inr i) = loc d w 0 (inr i) := by
  cases i with
  | inl i => rfl
  | inr i => exact loc_eq d w (pair_eq w i).symm (Nat.zero_le _)

theorem upper (a : Fin k) : (roof d w C).atHigh (inl (d.key a)) =
    loc d w (a.val+1) (s a).hub := (loc_high d w (w.step a).hub).symm

theorem upper_price (a : Fin k) : (roof d w C).q (inl (d.key a)) =
    (w.x (a.val+1)).q (s a).hub := by
  change price d s (w.x 0).q (inl (d.key a)) = _
  rw [price,d.read,(w.step a).postprice]

theorem upper_parity (x : Axes W I) :
    ((roof d w C).q x - ((outTree d w).metric d.even ((roof d w C).atHigh x) : ℤ)) % 2 = 0 := by
  rcases x with h|i
  · cases e : d.decode h with
    | none =>
      have g : (roof d w C).atHigh (inl h) = d.even := by
        change (grid d w).source h = _
        simp [Diagram.source,grid,plot,e]
      rw [g,Tree.metric_self]
      change (price d s (w.x 0).q (inl h) - _) % 2 = _
      simp [price,e]
    | some a =>
      rw [← (d.lookup ..).mp e,upper,upper_price]
      exact aligned d w _ a.isLt _
  rw [site]
  exact aligned d w _ (Nat.zero_le _) _

theorem parity (x y : Axes W I) :
    ((roof d w C).q x + (roof d w C).q y -
      ((outTree d w).metric ((roof d w C).atHigh x) ((roof d w C).atHigh y) : ℤ)) % 2 = 0 := by
  obtain ⟨l,r⟩ := (outTree d w).metric_parity d.even ((roof d w C).atHigh x) ((roof d w C).atHigh y)
  have := upper_parity d w C x
  have := upper_parity d w C y
  omega

theorem payment (i : I) : pairSum (roof d w C).q i = 2*S.fee i := by
  let z : Axes T I := inr (inl i)
  have t := (w.valid 0).real z
  generalize e : (w.x 0).nodes ((w.x 0).m z) = f at t
  have u : (plant S).mate z ≠ z := by simp [plant,mate,z]
  change (w.x 0).q z + (w.x 0).q ((plant S).mate z) = _
  have r : (plant S).pay z + (plant S).pay ((plant S).mate z) = 2*S.fee i := by
    rw [two_mul]; rfl
  rw [← r]
  cases t with
  | point b =>
    have h := (b.singleton z).mp rfl
    exact (u ((congrArg _ h).trans (b.fixed.trans h.symm))).elim
  | pair b =>
    rcases (b.two z).mp rfl with h|h
    · rw [h]; exact b.amount
    rw [h,b.returnTo,add_comm,add_comm ((plant S).pay _)]
    exact b.amount
  | fork => exact (w.bottom z _ _ _ _ e).elim

end FastLDMI.Harvest
