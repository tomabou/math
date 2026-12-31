import NR53.Canonical

/-! Grouping equal cuts gives the smallest possible number of
positive edges amongst all admissible routings. -/
set_option autoImplicit false
namespace NR53.Prices
open Finset Locations
variable {r e : ℕ} {D : Prices r e} {T : Selection r} {f g : Fin e → Fin e}

theorem live_at {i : Fin e} (hi : i ∈ D.live) (f : Fin e → Fin e) :
    f i ∈ (D.fold f).live := by
  rw [mem_live]
  exact (mem_live.mp hi).trans_le (single_le_sum (f := D.len)
    (s := piece f (f i) univ) (fun _ _ => Nat.zero_le _) (by simp [piece]))

theorem fewer (res : D.Respects T f) (simple : (D.fold f).Simple T)
    (also : D.Respects T g) :
    (D.fold f).live.card ≤ (D.fold g).live.card := by
  have move {i : Fin e} (h : i ∈ (D.fold f).live) : i ∈ D.live := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (D.fold_live f h)
    exact res.stays j hj
  apply card_le_card_of_injOn g
  · exact fun _ h => live_at (move h) g
  intro i hi j hj eq
  refine simple i hi j hj ?_
  intro x hx y hy
  exact (also.cuts i (move hi) x hx y hy).trans
    (eq.symm ▸ (also.cuts j (move hj) x hx y hy).symm : sep D x y (g i) ↔ sep D x y j)

theorem no_more (D : Prices r e) (f : Fin e → Fin e) :
    (D.fold f).live.card ≤ D.live.card :=
  (card_le_card (D.fold_live f)).trans card_image_le

end NR53.Prices
