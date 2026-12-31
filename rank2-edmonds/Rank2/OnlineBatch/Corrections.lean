import Rank2.OnlineBatch.Scatter
import Rank2.Large.Position

/-! Write the newly found correction back through the inverse address table. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large CompactIndex
variable {c m : ℕ} {G : Finset (Fin m)}

@[noinline, nospecialize] def Atlas.correction (t : Atlas G) (hc : limit m+8 ≤ c := by decide) :
    EC (CompactIndex.writeBack (fun i => (t.logical.address i).val)) (c+1) 3 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : Listing.fee (Fin G.card) = 1 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) = 1
    simp only [keyed_fee]
  have h : Fintype.card (Fin G.card) ≤ m := by simpa using G.card_le_univ
  have e := EC.enumerate (I:=Fin G.card)
    (p:=CompactIndex.writeBack (fun i => (t.logical.address i).val))
    (c:=c) (a:=1) (fun l hl => by
      rw [CompactIndex.writeBack,← hl]
      exact scatterList (fun i => EC.pull (p:=fun j : G =>
        Code.addr (A:=Vectors (Fin m) (Fin G.card)) j.val) (v:=id)
        t.location i (fun j => EC.addr j.val (by omega))) l
        (by have := limit_mono h;omega))
    (by rw [CompactIndex.writeBack,← Finset.card_univ,← length_ordered (Finset.univ : Finset (Fin G.card))]
        exact scatter_price _ _)
  rw [hfee] at e
  rw [← keyed_eq t.count t.exact_size]
  exact e

@[noinline, nospecialize] def set (G : Finset (Fin m)) (hc : limit m+24 ≤ c := by decide) :
    EC (Large.Position.set G) c 24 := by
  rw [Large.Position.set]
  let z := (atlas (A:=Both (Point m) (Point G.card)) (c:=c-6) G
    (by omega)).mono (show c-6+6 ≤ c by omega) le_rfl
  exact z.route (f:=fun t => CompactIndex.writeBack (fun i => (t.address i).val)) (b:=3)
    (fun t => (t.correction (c:=c-1) (by omega)).mono (show c-1+1 ≤ c by omega) le_rfl)

end Rank2.Online.Batch
