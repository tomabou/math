import Rank2.OnlineBatch.Level
import Rank2.Large.RowLookup

/-! The map from a compact row to its location in a wider panel is
itself an indexed dictionary. Both passes over the compact range use
the computed local size. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c : ℕ} {A : Wire} {G : Finset (Fin m)} {B : Finset (Line m)}

theorem limit_twice (m : ℕ) : limit (m*2) ≤ limit m+1 := by
  by_cases hm : m=0
  · subst m;decide
  rw [limit,limit,Nat.log_mul_base Nat.one_lt_two hm]

theorem limit_rows (G : Finset (Fin m)) :
    limit (Fintype.card (Line G.card)) ≤ limit m+1 := by
  rw [line_card]
  exact (limit_mono (Nat.mul_le_mul_right _
    (show G.card ≤ m by simpa using G.card_le_univ))).trans (limit_twice m)

abbrev Handles (G : Finset (Fin m)) (B : Finset (Line m)) :=
  Slots (Line G.card) (Option ↥B)

@[macro_inline] def Atlas.readKey (t : Atlas G) (B : Finset (Line m)) (i : Line G.card)
    (hc : 4 ≤ c := by decide) :
    EF (Flow.findKey (W:=A) (t.logical.outer i) B) c (limit m+4) := by
  have h : Fintype.card (Fin G.card) ≤ m := by simpa using G.card_le_univ
  exact (EF'.pull (p:=fun j : G => Flow.findKey (W:=A) (j.val,i.2) B) (v:=id)
    t.location i.1 (fun _ => EF.findKey _ _ hc)).mono le_rfl (by have := limit_mono h;omega)

@[macro_inline] def Atlas.addresses (t : Atlas G) (B : Finset (Line m))
    (hc : limit m+15 ≤ c := by decide) :
    EF' (Site.addresses (W:=A) t.logical B) (Slots.view id) c 11 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  rw [Site.addresses,← keyed_eq t.count t.exact_size]
  refine EF'.mono (a:=1+fee (Line G.card)+1+(fee (Line G.card)+1+1)+1)
    ?_ le_rfl (by omega)
  exact EF'.everyConst (a:=limit m+4) none
    (fun i => t.readKey B i (by omega)) (by omega)

@[macro_inline] def contains (G : Finset (Fin m)) (i : Fin m)
    (hc : 6 ≤ c := by decide) :
    EC (Site.contains (W:=A) G i) c 3 := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset G ?_ ?_
  · intro l hl
    rw [Site.contains,← hl]
    refine EC.anyAllL (a:=0) (fun _ => ?_) l (by omega)
    emit_ec
  rw [Site.contains,← length_ordered]
  exact AtLeast.anyAllL _ _

end Rank2.Online.Batch
