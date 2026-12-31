import Rank2.OnlineBatch.Masks

/-! Compressed control labels. A persistent dictionary is built once in
index order. Each replacement has a constructive depth invariant. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} [Fintype I] {N : ℕ}

abbrev Slots (I J : Type) [Fintype I] :=
  {t : Store I J // t.tree.depth ≤ limit (Fintype.card I)}

namespace Slots

def view (v : J → α) (u : Slots I J) (i : I) : α := v (u.val.read i).val

@[macro_inline] def assign (u : Slots I J) (i : I) (y : J) : Run (Slots I J) :=
  let t := u.val.put i y
  ⟨⟨t.val,(u.val.put_cost i y).2.2.le.trans u.property⟩,t.work+12,t.peak⟩

theorem view_assign [DecidableEq I] (v : J → α) (u : Slots I J) (i : I) (y : J) :
    view v (assign u i y).val = Function.update (view v u) i (v y) := by
  funext j
  simp only [assign,view,Store.read_put]
  by_cases h : i=j
  · subst j;simp
  simp only [h,↓reduceIte,Function.update_of_ne (Ne.symm h),view]

theorem assign_work (u : Slots I J) (i : I) (y : J) (h : Fintype.card I ≤ N) :
    (assign u i y).work+64 ≤ rate N := by
  have ht := u.property.trans (limit_mono h)
  have hw := (u.val.put_cost i y).1
  simp only [assign,rate,limit] at *
  omega

theorem assign_peak (u : Slots I J) (i : I) (y : J) : (assign u i y).peak=0 :=
  (u.val.put_cost i y).2.1

variable [Address I] [Listing I]

@[macro_inline] def blank (I : Type) [Fintype I] [Address I] [Listing I] (d : J) :
    Run (Slots I J) :=
  let f := fun _ : I => Run.step d 8
  let t := Listing.collect f
  ⟨⟨t.val,Listing.depth f⟩,t.work+16,t.peak⟩

theorem view_blank (d : J) (v : J → α) :
    view v (blank I d).val = fun _ => v d := by
  funext i
  simp only [blank,view,Listing.read,Run.step]

theorem blank_work (d : J) :
    (blank I d).work ≤ listCost (Listing.fee I+1+1) (Fintype.card I) := by
  have h := Listing.collect_work (fun _ : I => Run.step d 8)
  simp [Run.step] at h
  rw [Listing.listCost_plus]
  have ht := Listing.listCost_extra (Fintype.card I)
  dsimp only [blank,Run.step]
  omega

theorem blank_peak (d : J) : (blank I d).peak=0 := by
  rw [blank,Listing.collect_peak]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

end Slots
end Rank2.Online
