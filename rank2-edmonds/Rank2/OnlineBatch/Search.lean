import Rank2.OnlineBatch.Recur

/-! Initialize the search with a full ordered mask. No mask needs to
be allocated for an empty stack of layers. -/
set_option autoImplicit false
set_option maxRecDepth 3500
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r l : ℕ} {I J O T B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O]
    [Fintype T] [Address T] [Listing T]
    [Fintype B] [Address B] [Listing B] [DecidableEq B] [Numbered B]
    {b : Batches m B r} {u : Scheme n w H D} {v : LevelKernels d m a s T}

theorem fullLine (m : ℕ) : (full (Line m)).work ≤ listCost 16 m := by
  have h := full_cost (Line m)
  have ht : fee (Line m) = 3 := rfl
  rw [ht,line_card] at h
  apply h.trans
  have hm := limit_twice m
  have hv : 1 ≤ limit m := by unfold limit;omega
  have hs := Nat.mul_le_mul (show limit (m*2) ≤ 2*limit m from by omega)
    (show m*2+1 ≤ 2*(m+1) by omega)
  unfold listCost
  rw [Nat.mul_assoc 512,Nat.mul_assoc 512]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)) (by ring_nf;omega)

namespace LevelEC
@[macro_inline] def enter (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee T+4*fee B+2316 ≤ c :=
      by decide) :
    EF' (Site.recur u v α b p.logical Y.view O (pages x) (fun _ => Finset.univ))
      notes c 22 := by
  cases x with
  | nil =>
    rw [pages,Site.recur]
    let z : EC (Site.blank (W:=α.Gate d s B T O 0) m) c 2 := by emit_ec
    exact (EF'.exec (view:=notes (B:=B) (m:=m) (l:=0)) (EC.fst.pair z)
      (Series.nil,.pass)).mono le_rfl (by decide)
  | cons J x =>
    refine EF'.mono (c:=c-16+16) ?_ (by omega) le_rfl
    refine EF'.preparePaid (fun _ => full (Line m)) (full_value _) (fullLine m) rfl ?_ ?_
    · intro F hF
      rw [← hF]
      exact e.recur f α h p Y O (Series.cons J x) (Reader.const F) hb (by omega)
    rw [pages,Site.recur]
    exact Toll.prefix (Toll.weaken (e.front_price f _ _ _ _ _ _ _ hb) (by omega))

end LevelEC
end Rank2.Online.Batch
