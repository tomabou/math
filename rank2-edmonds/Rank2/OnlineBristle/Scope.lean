import Rank2.OnlineBatch.SliceGroup
import Rank2.OnlineBristle.Pivot

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open Online.Batch

variable [Address I] [Listing I]

/-- Store the selected rows, with their number and complete ordered
enumeration, once per active component. -/
structure Range (p : I → Bool) where
  items : List {i // p i = true}
  size : ℕ
  length : items.length = size
  sorted : Sorted items
  all : ∀ i, i ∈ items

@[instance_reducible] def Range.listing {p : I → Bool} (r : Range p) : Listing {i // p i = true} where
  fee := 1
  empty := r.items.isEmpty
  make _ := .step r.items 8
  test := List.isEmpty_iff
  sorted := r.sorted
  all := r.all
  work := by
    change 8 ≤ listCost 1 _
    unfold listCost Online.limit
    generalize r.items.length = n
    nlinarith
  peak := rfl

def restrict (p : I → Bool) : Run (Range p) :=
  let t := Batch.selected p
  let h := selected_ok p
  let s := t.val.attachWith (fun i => p i = true) (fun i he => (h.2.1 i).mp he)
  let r : Range p := ⟨s,t.val.length,List.length_attachWith,by
    have he : s.map Subtype.val = t.val := by
      simpa only [s,List.map_id,id_eq] using List.attachWith_map_val (f:=id)
        (fun i he => (h.2.1 i).mp he)
    have ht := h.1
    change Sorted t.val at ht
    unfold Sorted at ht
    rw [← he,List.pairwise_map] at ht
    exact ht, by
      intro i
      simp only [s,List.mem_attachWith]
      exact (h.2.1 _).mpr i.property⟩
  ⟨r,t.work+32*t.val.length+32,0⟩

variable [Fintype I]

omit [Listing I] in
theorem Range.count {p : I → Bool} (r : Range p) :
    r.size = Fintype.card {i // p i = true} := by
  let _ := r.listing
  exact r.length.symm.trans (Listing.length (I:={i // p i = true}))

theorem restrict_work (p : I → Bool) :
    (restrict p).work ≤ listCost (Listing.fee I+2) (Fintype.card I) := by
  have ht := selected_work p
  have hs : (Batch.selected p).val.length ≤ Fintype.card I := by
    simp only [Batch.selected,chain,restricted_eq,Run.step]
    exact List.length_filter_le .. |>.trans_eq Listing.length
  have hrate := Nat.mul_le_mul_right (Fintype.card I+1)
    (show 1 ≤ Online.limit (Fintype.card I) by unfold Online.limit; omega)
  change (Batch.selected p).work + 32*(Batch.selected p).val.length + 32 ≤ _
  unfold listCost at *
  rw [Nat.succ_mul (Listing.fee I+1),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 512] at ht
  omega

end Rank2.OnlineBristle

