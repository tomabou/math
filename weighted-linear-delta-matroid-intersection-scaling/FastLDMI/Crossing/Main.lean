import FastLDMI.Crossing.Account

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open scoped symmDiff
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  {S : Chart T I K} {t : Finset T} {d : Finset I} {B : Mat (Axes T I) K} {a₀ : ℕ}
  {D H : Finset (Axes T I)} {E : Fin k → Event (Axes T I) K}

/-- Before an exchange the same vector of per-event charges works for all
slices of all marked ancestor chains in this tape. -/
theorem before {w : Unroll.Path (plant S) D E} {A : Matrix (Axes T I) (Axes T I) K}
    (f : Harvest.Closed w A) (r : Matched S (w.x k).q)
    (nn : S.nonneg) (c : ∀ e, S.tight ∅ e → e = ∅) (v : S.tight t d) :
    ∃ b : Fin k → ℕ, Width E (axes t d) b ∧ (∑ a, b a) ≤ t.card + 2*d.card := by
  obtain ⟨b,e,h⟩ := width f (separate_before nn c v)
  rw [initial_fee w v r,zero_add,axes_card,← Nat.cast_sum] at h
  exact ⟨b,e,by omega⟩

/-- After pivoting and charging the observation fee, the total extra
budget is twice the fee per selected pair. This includes the zero-fee
intermediate forest. The paid terminal prices are retained on those
physical axes although the terminals have been removed from the chart. -/
theorem after {w : Unroll.Path (plant (S.forward B t d a₀)) D E}
    {A : Matrix (Axes T I) (Axes T I) K}
    (f : Harvest.Closed w A) (r : ∀ x ∈ t, (w.x k).q (inl x) = 2*S.price x)
    (nn : S.nonneg) (c : ∀ e, S.tight ∅ e → e = ∅) (v : S.Step t d B) :
    ∃ b : Fin k → ℕ, Width E (axes t d) b ∧
      (∑ a, b a) ≤ t.card + 2*d.card + 2*a₀*d.card := by
  obtain ⟨b,e,h⟩ := width f (separate_after nn c v a₀)
  rw [switched_fee w v r,axes_card,← Nat.cast_sum] at h
  refine ⟨b,e,?_⟩
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem paid {X Y : Store (Axes T I) K} {L M : Matrix (Axes T I) (Axes T I) K}
    (v : S.Step t d B) (h : Matched S X.q) (u : Forest (plant S) All X L)
    (z : Assembled (plant S) (plant (S.forward B t d 0)) (axes t d) X.toBed Y L M) :
    ∀ x ∈ t, Y.q (inl x) = 2*S.price x := by
  intro x d
  have b := (Distance.pivotAt v h).singleton u.toSurface z (i:=inl x) rfl
  simpa [Polar.flipPrice,d,h x (v.chosen.1.1 d)] using b


end
end FastLDMI.Crossing
