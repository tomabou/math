import Rank2.OnlineBatch.Payload

/-! Extract one improving numerical point. The pass measuring the
support is paid by the rank computation of its compact index. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Polynomial
variable {m c n w H D d s q k r : ℕ} {I J O : Type}
    [Fintype I] [Address I] [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O] {u : Scheme n w H D}
    {P Q : ℕ[X]} {y : Contact.Aligner d q w P} {t : Tester d m r Q}

@[macro_inline] def TestEC.obtainAt (e : TestEC t k) (a : AlignEC y)
    (f : SchemeEC u) (α : Site m I J) (S : Finset (Fin m))
    (z : ℕ) (hz : z=S.card)
    (hc : k+2*limit m+fee O+3*fee J+8192 ≤ c := by decide) :
    EC (Site.obtainPoint (s:=s) (O:=O) u y t α S)
      c (2*fee O+fee J+475) := by
  rw [Site.obtainPoint]
  refine EC.mono (a:=fee O+241+(fee O+fee J+233)+1) ?_ le_rfl (by omega)
  refine EC.seq (a:=fee O+241) (b:=fee O+fee J+233)
    (f.payload α S (by omega)) ?_
  rw [← hz]
  exact e.locate a f (by omega)

@[macro_inline] def TestEC.obtain (e : TestEC t k) (a : AlignEC y)
    (f : SchemeEC u) (α : Site m I J) (S : Finset (Fin m))
    (hc : k+2*limit m+fee O+3*fee J+8193 ≤ c := by decide) :
    EC (Site.obtainPoint (s:=s) (O:=O) u y t α S)
      c (2*fee O+fee J+477) := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.prepareEq (i:=S.card) (fun _ => measure S)
    (by rw [measure_eq];rfl) (measure_work S) (by rw [measure_eq];rfl)
    (fun z hz => e.obtainAt a f α S z hz (by omega)) ?_
  rw [Site.obtainPoint]
  exact AtLeast.seq (SchemeEC.payload_price _ _ _) (AtLeast.none _)

end Rank2.Online.Batch
