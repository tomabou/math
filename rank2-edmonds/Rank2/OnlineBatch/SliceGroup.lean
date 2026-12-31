import Rank2.OnlineBatch.Batches
import Rank2.Large.ChunkStart

/-! A filtered range is prepared by one ordered enumeration. The
same procedure applies to any constant-time predicate on row labels. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {n : ℕ} {I U : Type} [Address I] [Listing I] [Fintype I]

def restricted (p : I → Bool) : List I → Run (List I)
  | [] => .step [] 8
  | i::l =>
    let t := restricted p l
    .step (if p i then i::t.val else t.val) (t.work+32)

omit [Address I] [Listing I] [Fintype I] in
theorem restricted_eq (p : I → Bool) (l : List I) :
    restricted p l = .step (l.filter p) (32*l.length+8) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [restricted,ih,List.filter_cons,List.length_cons,Run.step,Nat.mul_succ]

def selected (p : I → Bool) := chain (Listing.make (I:=I) ()) (restricted p)

omit [Fintype I] in
theorem selected_ok (p : I → Bool) :
    Sorted (selected p).val ∧ (∀ i, i ∈ (selected p).val ↔ p i = true) ∧
      (selected p).peak=0 := by
  simp only [selected,chain,restricted_eq,Run.step,List.mem_filter,Listing.all,
    Listing.peak,true_and,Nat.max_zero,and_true,iff_self,implies_true]
  exact (Listing.sorted (I:=I)).sublist (List.filter_sublist)

theorem selected_work (p : I → Bool) :
    (selected p).work ≤ listCost (fee I+1) (Fintype.card I) := by
  have h := listing_fee (I:=I)
  have t := Nat.mul_le_mul_right (Fintype.card I+1)
    (show 1 ≤ limit (Fintype.card I) by unfold limit;omega)
  simp only [selected,chain,restricted_eq,Run.step,Listing.length,listCost] at *
  rw [Nat.succ_mul (fee I),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 512] at h
  omega

omit [Fintype I] in
theorem selected_order (p : I → Bool) (B : Finset I) (h : ∀ i, i ∈ B ↔ p i = true) :
    (selected p).val = ordered B := by
  obtain ⟨hs,he,-⟩ := selected_ok p
  have hp : (selected p).val.Perm (ordered B) :=
    (List.perm_ext_iff_of_nodup hs.nodup (nodup_ordered _)).mpr (by simp [he,h])
  apply List.Perm.eq_of_pairwise' (r:=Address.before) _ _ hp
  · exact List.Pairwise.imp (fun z => le_of_lt z) hs
  exact List.Pairwise.imp (fun z => le_of_lt z) (pairwise_ordered _)

theorem chunk_order (f : I ↪ Fin n × U) (j : Fin n) :
    (selected (fun i => decide ((f i).1=j))).val = ordered (Chunks.rows f j) :=
  selected_order _ _ (by simp [Chunks.on_panel])

end Rank2.Online.Batch
