import Rank2.OnlineBatch.Enroll
import Rank2.Large.Process

/-! Execute the active branch of a local test, including the cost of
selection, numerical detection, and immediate chart normalization. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Polynomial Listing
variable {d M r m n w H D c k : ℕ} {P : ℕ[X]} {q : Tester d M r P}
    {u : Scheme n w H D} {T I : Type} [Fintype T] [Address T] [Listing T] [DecidableEq T]
    [Fintype I] [Address I] [Listing I]

@[macro_inline] def TestEC.review (e : TestEC q k) (f : SchemeEC u)
    (hc : k+3*fee T+fee I+48 ≤ c := by decide) :
    EF (Review.run (m:=m) (I:=I) (T:=T) q u) c (fee T+fee I+132) := by
  let s := ((e.findUnder (T:=T) (m:=m) (show k ≤ c by omega) (by omega)).pre
    (EC.snd (A:=Mat I (Line m)))).keep
  let t := detect (A:=Review.Mid d m I T) (I:=I) (T:=Line m) (J:=Line m)
    (c:=c-fee (I × Line m)-1) (EC.fst.seq EC.fst) (EC.snd.seq EC.fst)
    (by change 3+3+3+8 ≤ c-(fee I+3+1)-1;omega)
  have hfee : fee (I × Line m) = fee I+3+1 := rfl
  rw [Review.run]
  refine EF'.mono (a:=1+1+(fee T+80)+1+1+(1+fee (I × Line m)+1+35+1)+1)
    ?_ le_rfl (by omega)
  refine EF'.bind (view:=id) s (fun _ => EF'.bind (a:=1+fee (I × Line m)+1) (b:=35) (view:=id)
    (t.mono (by omega) le_rfl) ?_)
  rintro (_|⟨i,j⟩)
  · exact EF.exec (f.normalized (EC.snd.seq EC.fst)
      (by change 3*3+3*3+10 ≤ c;omega)) _
  exact (EF.exec (EC.snd.seq EC.fst) _).mono le_rfl (by omega)

end Rank2.Online.Batch
