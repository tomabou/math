import Rank2.OnlineBatch.SelectPoint

/-! Compute the unshifted panel of a requested support. Both
occurrences of a compact coordinate are resolved through its index. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c n w H D : ℕ} {A : Finset (Fin m)}
    {I J : Type} [Fintype I] [Fintype J] {u : Scheme n w H D}

@[macro_inline] def Atlas.permute (s : Atlas A)
    (B : Finset (Line m)) (h : coords A ⊆ B)
    (hc : 2*limit m+12 ≤ c := by decide) :
    EC (Code.getRows (Site.orderedRow s.logical h) (Site.orderedRow s.logical h)) c 4 := by
  letI := keyed s.count s.exact_size
  letI := keyedList s.count s.exact_size
  have hfee : fee (Line A.card)=3 := by
    change @Listing.fee _ _ (keyedList s.count s.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  let r := limit (Fintype.card (Fin A.card))
  have ht : r ≤ limit m := limit_mono (by simpa using A.card_le_univ)
  refine EC.mono (a:=fee (Line A.card)+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=fee (Line A.card)+1) (fun i => EC.tab (a:=r+(r+0+1)+1)
    (fun j => ?_) (by omega)) (by omega)
  let a : A → B := fun z => ⟨(z.val,i.2),h ((in_coords ..).mpr z.property)⟩
  let b : A → B := fun z => ⟨(z.val,j.2),h ((in_coords ..).mpr z.property)⟩
  refine EC.pull (c:=c) (a:=r+0+1)
    (p:=fun z : A => Code.get .arg (a z) (Site.orderedRow s.logical h j))
    (v:=id) s.location i.1 ?_
  intro z
  exact EC.pull (c:=c) (a:=0) (p:=fun w : A => Code.get .arg (a z) (b w))
    (v:=id) s.location j.1 (fun w => by emit_ec)

noncomputable def beforePart (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) (B : Finset (Line m)) (h : coords A ⊆ B) :
    Code α.Frame (Mat (Line A.card) (Line A.card)) :=
  let f := Site.orderedRow s h
  (u.localAdvance B α.W α.base α.moved).seq (Code.getRows f f)

omit [Fintype I] [Fintype J] in
theorem beforePart_eq (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) (B : Finset (Line m)) (h : B=coords A) :
    Site.before u α s = beforePart u α s B h.ge := by subst B;rfl

omit [Fintype I] [Fintype J] in
theorem before_price (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) :
    AtLeast (Site.before u α s) (coords A).card := by
  rw [Site.before,coords_size,← line_card]
  refine AtLeast.weaken (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)) (by omega)

namespace SchemeEC
@[macro_inline] def before (f : SchemeEC u) (α : Site m I J) (s : Atlas A)
    (hc : 2*limit m+18 ≤ c := by decide) :
    EC (Site.before u α s.logical) c 40 := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.prepareEq (fun _ => rows A) (rows_eq A)
    ((Nat.le_add_right _ 32).trans (rows_work A)) (rows_peak A) ?_
    (before_price _ _ _)
  intro B hB
  rw [beforePart_eq u α _ B hB]
  let y : EC α.base (c-1) 3 := by emit_ec
  let x : EC α.moved (c-1) 7 := by emit_ec
  let a := f.times (cut B α.W y (by omega)) x (by change 8+1+1+1 ≤ _;omega)
  let b := f.times a (cut α.W B y (by omega)) (by change 8+1+1+1 ≤ _;omega)
  let z := plus (cut B B y (by omega)) b (by change 8+1+1 ≤ _;omega)
  exact (z.seq (s.permute B hB.ge (by omega))).mono le_rfl (by simp only [Auto.feeSet];omega)

end SchemeEC
end Rank2.Online.Batch
