import Rank2.OnlineBatch.PairRows

/-! Initialize a label map from a constant-work indexing rule.
This also handles empty codomains when the index type is empty. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J : Type} [Fintype I] [Address I] [Listing I]

namespace Slots

@[macro_inline] def initialized (v : I → J) : Run (Slots I J) :=
  let f := fun i => Run.step (v i) 8
  let t := Listing.collect f
  ⟨⟨t.val,Listing.depth f⟩,t.work+16,t.peak⟩

theorem view_initialized (v : I → J) :
    view id (initialized v).val = v := by
  funext i
  simp only [initialized,view,Listing.read,Run.step,id_eq]

theorem initialized_work (v : I → J) :
    (initialized v).work ≤ listCost (Listing.fee I+1+1) (Fintype.card I) := by
  have h := Listing.collect_work (fun i => Run.step (v i) 8)
  simp [Run.step] at h
  rw [Listing.listCost_plus]
  have ht := Listing.listCost_extra (Fintype.card I)
  dsimp only [initialized,Run.step]
  omega

theorem initialized_peak (v : I → J) : (initialized v).peak=0 := by
  rw [initialized,Listing.collect_peak]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

end Slots

@[macro_inline] def EF.initialize {A : Wire} [DecidableEq I] {p : I → Flow A A J} {a c : ℕ}
    (d : I → J) (e : ∀ i, EF (p i) c a) (hc : a+1 ≤ c := by decide) :
    EF' (Flow.everyAll p d) (Slots.view id)
      (c+Listing.fee I+(Listing.fee I+1+1)) (1+Listing.fee I+1+(Listing.fee I+1+1)+1) :=
  EF'.everyLoad (fun _ => Slots.initialized d) (Slots.view_initialized d)
    (Slots.initialized_work d) (Slots.initialized_peak d) e hc

@[instance_reducible] def sized (n : ℕ) {m : ℕ} (h : n=m) : Listing (Fin m) := h ▸ Listing.fin n

theorem sized_eq (n m : ℕ) (h : n=m) : sized n h = Listing.fin m := by
  subst m;rfl

end Rank2.Online
