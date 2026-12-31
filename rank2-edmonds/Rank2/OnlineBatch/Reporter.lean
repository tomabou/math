import Rank2.OnlineBatch.Judge
import Rank2.OnlineBatch.Scale

/-! Report a generator for the failed test. An empty scan terminates
without generating the attaining row. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Polynomial
variable {m d M n r w H D c k : ℕ} {P : ℕ[X]} {q : Tester d M r P}
    {u : Scheme n w H D} {T : Type} [Fintype T] [Address T] [Listing T] [DecidableEq T]

@[macro_inline] def generator (hc : fee T+26 ≤ c := by decide) :
    EF (Reporter.generator (d:=d) (m:=m) (T:=T)) c (fee T+8) := by
  have hh : fee (Unit × T) = 1+fee T+1 := rfl
  let v := detect (A:=Reporter.Live d m T) (I:=Unit) (T:=Line m) (J:=T)
    (c:=c-fee (Unit × T)-1) EC.snd
    (EC.fst.seq (EC.fst.seq (EC.snd.seq (EC.snd.seq EC.snd))))
    (by change 1+9+3+8 ≤ _;omega)
  rw [Reporter.generator]
  refine EF'.mono (a:=1+fee (Unit × T)+1+(1+1)+1+1) ?_ le_rfl (by omega)
  exact ((v.mono (by omega) le_rfl).after (f:=fun _ => .snd) (fun _ => EC.snd)).map
    (Option.map Prod.snd) (fun _ => rfl)

@[macro_inline] def SchemeEC.get (f : SchemeEC u) (hc : fee T+26 ≤ c := by decide) :
    EF (Reporter.get (d:=d) (m:=m) (T:=T) u) c (fee T+57) := by
  let s := detect (A:=Reporter.Sample d m T) (I:=Unit) (T:=Line m) (J:=Line m)
    (c:=c-6) (EC.fst.seq EC.fst) (EC.snd.seq EC.fst)
    (by change 3+3+3+8 ≤ _;omega)
  rw [Reporter.get]
  refine EF'.mono (a:=7+(fee T+49)+1) ?_ le_rfl (by omega)
  refine EF'.bind (a:=7) (b:=fee T+49) (view:=id)
    (s.mono (by change c-6+5+1 ≤ _;omega) le_rfl) ?_
  rintro (_|⟨_,j⟩)
  · exact (EF.exec (EC.fst.seq EC.fst) _).mono le_rfl (by omega)
  exact ((generator (c:=c) hc).pre (EC.arg.pair (f.apply j (by omega)))).mono
    le_rfl (by omega)

@[macro_inline] def TestEC.reportRaw (e : TestEC q k) (f : SchemeEC u)
    (hc : k+3*fee T+48 ≤ c := by decide) :
    EF (Reporter.report (m:=m) (T:=T) q u) c (2*fee T+142) := by
  let s := ((e.findUnder (T:=T) (m:=m) (show k ≤ c by omega) (by omega)).pre
    (EC.snd (A:=Reporter.LineRow m))).keep
  rw [Reporter.report]
  refine EF'.mono (a:=1+1+(fee T+80)+1+1+(fee T+57)+1) ?_ le_rfl (by omega)
  exact EF'.bind s (fun _ => f.get (by omega))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def TestEC.reportExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Testing d M))
    (e : TestEC guarded.spec.tester.tests k) (f : SchemeEC guarded.spec.kernel.scheme)
    (hc : k+3*fee T+48 ≤ c)
    (height : K → ℕ) (data : Storage (Reporter.Input d m T) K) :=
  (TestEC.reportRaw e f hc).run height data

@[noinline, nospecialize] def TestEC.reportJob (guarded : Guard (Testing d M))
    (e : TestEC guarded.spec.tester.tests k) (f : SchemeEC guarded.spec.kernel.scheme)
    (hc : k+3*fee T+48 ≤ c) :
    EF (Reporter.report (m:=m) (T:=T) guarded.spec.tester.tests guarded.spec.kernel.scheme) c (2*fee T+142) :=
  { run := fun height data => TestEC.reportExec guarded e f hc height data
    ok := (TestEC.reportRaw e f hc).ok
    same := (TestEC.reportRaw e f hc).same }

@[macro_inline] def TestEC.report (e : TestEC q k) (f : SchemeEC u)
    (hc : k+3*fee T+48 ≤ c := by decide) :
    EF (Reporter.report (m:=m) (T:=T) q u) c (2*fee T+142) :=
  Guard.call (P:=fun g : Testing d M =>
      TestEC g.tester.tests k → SchemeEC g.kernel.scheme → EF (Reporter.report (m:=m) (T:=T) g.tester.tests g.kernel.scheme) c (2*fee T+142))
    (fun g e f => TestEC.reportJob g e f hc)
    (Testing.mk (Kernel.mk u) (TestPack.mk q)) e f

end Rank2.Online.Batch
