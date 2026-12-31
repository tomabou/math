import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Contact

/-! Locate the contact column and apply the bounded three-way
alignment evaluator only to the chosen response. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Polynomial
variable {m d M F n w H D c k r t : ℕ} {I J : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    {u : Scheme n w H D} {P Q : ℕ[X]} {y : Contact.Aligner d M w P}
    {q : Tester d F r Q}

namespace AlignEC
structure Kit (d : ℕ) where
  {M n w H D : ℕ}
  {P : ℕ[X]}
  scheme : Scheme n w H D
  aligner : Contact.Aligner d M w P

@[macro_inline] def singleRaw (a : AlignEC y) (f : SchemeEC u)
    (B : Finset J) (i : I) (j : Line m) (hc : 8192 ≤ c := by decide) :
    EC (Contact.single u y B i j) c 139 := by
  rw [Contact.single]
  refine EC.seq (a:=10) (b:=128) ?_ ((a.merge m).mono hc le_rfl)
  refine EC.pair (a:=7) (b:=2) ?_ (f.contact ?_ ?_ ?_ ?_ ?_ (by change 1+330 ≤ c;omega))
  all_goals emit_ec

set_option maxHeartbeats 126000 in
@[noinline, nospecialize] def singleExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kit d))
    (a : AlignEC guarded.spec.aligner) (f : SchemeEC guarded.spec.scheme)
    (B : Finset J) (i : I) (j : Line m) (hc : 8192 ≤ c)
    (height : K → ℕ) (data : Storage (Contact.Tested d m I J) K) :=
  (singleRaw a f B i j hc).run height data

@[noinline, nospecialize] def singleJob (guarded : Guard (Kit d))
    (a : AlignEC guarded.spec.aligner) (f : SchemeEC guarded.spec.scheme)
    (B : Finset J) (i : I) (j : Line m) (hc : 8192 ≤ c) :
    EC (Contact.single guarded.spec.scheme guarded.spec.aligner B i j) c 139 :=
  { run := fun height data => singleExec guarded a f B i j hc height data
    ok := (singleRaw a f B i j hc).ok
    same := (singleRaw a f B i j hc).same }

@[macro_inline] def single (a : AlignEC y) (f : SchemeEC u)
    (B : Finset J) (i : I) (j : Line m) (hc : 8192 ≤ c := by decide) :
    EC (Contact.single u y B i j) c 139 :=
  Guard.call (P:=fun g : Kit d =>
      AlignEC g.aligner → SchemeEC g.scheme → EC (Contact.single g.scheme g.aligner B i j) c 139)
    (fun g a f => singleJob g a f B i j hc)
    (Kit.mk u y) a f

@[macro_inline] def post (a : AlignEC y) (f : SchemeEC u)
    (B : Finset J) (o : Option (I × Line m)) (hc : 8192 ≤ c := by decide) :
    EC (Contact.post u y B o) c 139 := by
  rcases o with (_|⟨i,j⟩)
  · rw [Contact.post]
    emit_ec
  rw [Contact.post]
  exact a.single f B i j hc

end AlignEC

structure Locator (d F : ℕ) where
  {r : ℕ}
  {Q : ℕ[X]}
  align : AlignEC.Kit d
  test : Tester d F r Q

@[macro_inline] def TestEC.locateRaw (e : TestEC q k) (a : AlignEC y) (f : SchemeEC u)
    (hc : k+fee I+3*fee J+8192 ≤ c := by decide) :
    EC (Contact.locate (I:=I) (J:=J) (m:=m) u y q) c (fee I+fee J+233) := by
  let s := ((e.findUnder (T:=J) (m:=m) (show k ≤ c by omega) (by omega)).pre
    (EC.fst (B:=Mat (Line m) (Line m)) |>.seq (EC.snd (A:=Mat I (Line m))))).keep
  let t := detect (A:=Contact.Tested d m I J) (I:=I) (T:=Line m) (J:=Line m)
    (c:=c-fee (I × Line m)-1) (EC.fst.seq (EC.fst.seq EC.fst)) (EC.snd.seq EC.fst)
    (by change 5+3+3+8 ≤ c-(fee I+3+1)-1;omega)
  have h : fee (I × Line m) = fee I+3+1 := rfl
  rw [Contact.locate]
  refine EC.mono (a:=3+1+(fee J+80)+1+1+(1+fee (I × Line m)+1+139+1)+1)
    ?_ le_rfl (by omega)
  refine EF'.route s (fun B => ?_)
  exact EF'.route (a:=1+fee (I × Line m)+1) (b:=139) (t.mono (by omega) le_rfl) (fun o => a.post f B o (by omega))

set_option maxHeartbeats 128000 in
@[noinline, nospecialize] def TestEC.locateExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Locator d F))
    (e : TestEC guarded.spec.test k) (a : AlignEC guarded.spec.align.aligner) (f : SchemeEC guarded.spec.align.scheme)
    (hc : k+fee I+3*fee J+8192 ≤ c)
    (height : K → ℕ) (data : Storage (Contact.Task d m I J) K) :=
  (TestEC.locateRaw e a f hc).run height data

@[noinline, nospecialize] def TestEC.locateJob (guarded : Guard (Locator d F))
    (e : TestEC guarded.spec.test k) (a : AlignEC guarded.spec.align.aligner) (f : SchemeEC guarded.spec.align.scheme)
    (hc : k+fee I+3*fee J+8192 ≤ c) :
    EC (Contact.locate (I:=I) (J:=J) (m:=m) guarded.spec.align.scheme guarded.spec.align.aligner guarded.spec.test) c (fee I+fee J+233) :=
  { run := fun height data => TestEC.locateExec guarded e a f hc height data
    ok := (TestEC.locateRaw e a f hc).ok
    same := (TestEC.locateRaw e a f hc).same }

@[macro_inline] def TestEC.locate (e : TestEC q k) (a : AlignEC y) (f : SchemeEC u)
    (hc : k+fee I+3*fee J+8192 ≤ c := by decide) :
    EC (Contact.locate (I:=I) (J:=J) (m:=m) u y q) c (fee I+fee J+233) :=
  Guard.call (P:=fun g : Locator d F =>
      TestEC g.test k → AlignEC g.align.aligner → SchemeEC g.align.scheme → EC (Contact.locate (I:=I) (J:=J) (m:=m) g.align.scheme g.align.aligner g.test) c (fee I+fee J+233))
    (fun g e a f => TestEC.locateJob g e a f hc)
    (Locator.mk (AlignEC.Kit.mk u y) q) e a f

end Rank2.Online.Batch
