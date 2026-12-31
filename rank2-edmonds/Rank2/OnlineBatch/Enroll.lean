import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Service
import Rank2.Large.Enroll

/-! Enroll the independent local columns and hand the measured address
book on to the sparse broadcast. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m N w H D c : ℕ} {u : Scheme N w H D} {G : Finset (Fin m)}

def localBasis {I : Type} (y : Atlas G × Finset I) :=
  (y.1.logical,y.2)

@[macro_inline] def SchemeEC.enrollAt (f : SchemeEC u) (t : Atlas G)
    (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : 2*limit m+3*fee I+20 ≤ c := by decide) :
    EF (u.enrollAt t.logical I) c (fee I+120) := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  let r := t.panel (c:=c) (by omega)
  rw [Scheme.enrollAt]
  rw [← keyed_eq t.count t.exact_size] at r ⊢
  let e := f.renew (E:=Line G.card) (I:=I) (c:=c) EC.fst EC.snd (by omega)
  let z := EC.pair (EC.seq (EC.fst (B:=Mat (Line G.card) I)) (t.block (c:=c) (by omega))) EC.snd
  refine EF'.mono (a:=8+1+(4*1+3*1+3*fee (Line G.card)+fee I+48)+1+1+(19+1)+1) ?_
    le_rfl (by omega)
  exact EF'.fixed (b:=8) (a:=4*1+3*1+3*fee (Line G.card)+fee I+48) (d:=19) e z (EC.pair
    ((EC.pair (EC.fst.seq EC.fst) EC.snd).seq r) (EC.fst.seq EC.snd))

@[macro_inline] def SchemeEC.enrollRaw (f : SchemeEC u) (G : Finset (Fin m))
    (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : 2*limit m+3*fee I+24 ≤ c := by decide) :
    EF' (u.enroll G I) localBasis c (fee I+142) := by
  let e := (atlas (A:=Scheme.Window G I) (c:=c-6) G (by omega)).mono
    (show c-6+6 ≤ c by omega) le_rfl
  rw [Scheme.enroll]
  refine EF'.mono (a:=20+(fee I+120+1)+1) ?_ le_rfl (by omega)
  exact EF'.bind e (fun t =>
    (f.enrollAt (c:=c) t I (by omega)).map (fun F => (t,F)) (fun _ => rfl))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def SchemeEC.enrollExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (G : Finset (Fin m))
    (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : 2*limit m+3*fee I+24 ≤ c)
    (height : K → ℕ) (data : Storage (Scheme.Window G I) K) :=
  (SchemeEC.enrollRaw f G I hc).run height data

@[noinline, nospecialize] def SchemeEC.enrollJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (G : Finset (Fin m))
    (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : 2*limit m+3*fee I+24 ≤ c) :
    EF' (guarded.spec.scheme.enroll G I) localBasis c (fee I+142) :=
  { run := fun height data => SchemeEC.enrollExec guarded f G I hc height data
    ok := (SchemeEC.enrollRaw f G I hc).ok
    same := (SchemeEC.enrollRaw f G I hc).same }

@[macro_inline] def SchemeEC.enroll (f : SchemeEC u) (G : Finset (Fin m))
    (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : 2*limit m+3*fee I+24 ≤ c := by decide) :
    EF' (u.enroll G I) localBasis c (fee I+142) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EF' (g.scheme.enroll G I) localBasis c (fee I+142))
    (fun g f => SchemeEC.enrollJob g f G I hc)
    (Kernel.mk u) f

end Rank2.Online.Batch
