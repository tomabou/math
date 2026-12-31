import Rank2.OnlineBatch.MeasureGroup
import Rank2.OnlineBatch.InverseIndex

/-! A local address book is a pair of persistent dictionaries together
with its measured length. The length pass is charged to the rank pass. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large CompactIndex
variable {m c : ℕ} {A : Wire}

theorem index_price (G : Finset (Fin m)) : Toll (compute (W:=A) G) G.card := by
  unfold compute ranks
  refine Toll.weaken (Toll.bind (Toll.everyAll ?_ _) (fun r => Toll.map (invert_price r) _)) ?_
  · intro i
    unfold rankOne
    exact Toll.weaken (Toll.bind (Toll.runOn (Toll.readBits _ _) (AtLeast.none _))
      (fun _ => Toll.note _ (AtLeast.none _))) (Nat.zero_le _)
  simp [Fintype.card_coe]

@[macro_inline] def atlasAt (G : Finset (Fin m)) (n : ℕ) (hn:n=G.card)
    (hc : limit (Fintype.card G)+18 ≤ c := by decide) :
    EF' (compute (W:=A) G) Atlas.logical (c+4+1) (7+(9+1)+1) :=
  EF'.bind (f:=fun r => (invert r).map (Book.mk r)) (view:=Slots.view id)
    (indices G n hn (by omega))
    (fun r => (locations (c:=c) r n hn (by omega)).map (fun j => ⟨n,hn,r,j⟩) (fun _ => rfl))

@[noinline, nospecialize] def atlas (G : Finset (Fin m)) (hc : limit m+18 ≤ c := by decide) :
    EF' (compute (W:=A) G) Atlas.logical (c+6) 20 := by
  have h : Fintype.card G ≤ m := by simpa using G.card_le_univ
  exact EF'.prepareEq (i:=G.card) (n:=G.card) (c:=c+4+1) (a:=18) (d:=1)
    (fun _ => sized G none) (by rw [sized_eq];rfl) (sized_work G none le_rfl le_rfl)
    (by rw [sized_eq];rfl) (fun n hn => atlasAt (c:=c) G n hn
      (by have := limit_mono h;omega)) (index_price G)

end Rank2.Online.Batch
