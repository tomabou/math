import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Source
import Rank2.OnlineBatch.Dual

/-! One survey consists of the coloring, selection of the narrow band,
and the primary and secondary rank tests. All counter limits are
checked before constructing the trial descriptors. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch.FactoryEC
open Large Large.Batch Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}
variable {I J Y : Type}
    [Fintype I] [Address I] [Listing I] [Numbered I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype Y] [Address Y] [Listing Y] [DecidableEq Y]

omit [Numbered I] [DecidableEq I] in
theorem class_bound (hi : Fintype.card I ≤ 4*width m) (hf : fee I ≤ 3)
    (hc : allowance m r k ≤ c) :
    Dye.priceCap (r^8) I (Line m) ≤ c ∧ limit (bands r)+limit m+20 ≤ c := by
  have h₁ := limit_mono (Nat.mul_le_mul_left (bands r) hi)
  have h₂ := limit_mono (show bands r ≤ bands r*2 by omega)
  unfold allowance at hc
  unfold Dye.priceCap Dye.charge
  rw [line_size,Fintype.card_prod,Fintype.card_fin]
  change 24*(8*limit (bands r*Fintype.card I)+8*limit (m*2)+8*(fee I+3)+128) +
    8*limit (bands r)+1024 ≤ c ∧ _
  omega

@[macro_inline] def classesRaw (_e : FactoryEC u k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF' (Survey.collect u hi t.group) Registered.logical c 23 := by
  obtain ⟨hh,hl⟩ := class_bound hi hf hc
  rw [Survey.collect,←t.eq]
  refine EF'.bind (a:=0) (b:=22) (Dye.program (I:=I) (r^8) t.lines
    (by rw [line_size];omega) hh) ?_
  exact fun v => Registered.stamp v hl

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def classesExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hf : fee I ≤ 3) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Mat I (Line m)) K) :=
  (classesRaw e t hm hi hf hc).run height data

@[noinline, nospecialize] def classesJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF' (Survey.collect guarded.spec.resource hi t.group) Registered.logical c 23 :=
  { run := fun height data => classesExec guarded e t hm hi hf hc height data
    ok := (classesRaw e t hm hi hf hc).ok
    same := (classesRaw e t hm hi hf hc).same }

@[macro_inline] def classes (e : FactoryEC u k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF' (Survey.collect u hi t.group) Registered.logical c 23 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF' (Survey.collect g.resource hi t.group) Registered.logical c 23)
    (fun g e => classesJob g e t hm hi hf hc)
    (Factory.mk u) e

@[macro_inline] def testRaw (e : FactoryEC u k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.guard u hi hj t.logical) c 0 := by
  have hw := admissible hc
  rw [Survey.guard]
  refine EF'.test (a:=0) (b:=Registered.charge r+2001) (d:=4) ?_
    (fun _ => ?_) (fun _ => EF.exec (EC.snd.seq EC.fst) false) (by omega)
  · exact EC.le (EC.number (t.part.index+1) (by omega))
      (EC.number ((r^8)^2) (by omega)) (by omega)
  refine onTest (t.part.index < (r^8)^2) ?_ ?_
  · intro h
    rw [dite_eq_left (show t.logical.Fit from h)]
    exact e.dual t hi hj h hf hg hc
  intro h
  rw [dite_eq_right (show ¬t.logical.Fit from h)]
  exact (EF.exec (EC.snd.seq EC.fst) false).mono le_rfl (by omega)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def testExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Dual.Input d m I J) K) :=
  (testRaw e t hi hj hf hg hc).run height data

@[noinline, nospecialize] def testJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.guard guarded.spec.resource hi hj t.logical) c 0 :=
  { run := fun height data => testExec guarded e t hi hj hf hg hc height data
    ok := (testRaw e t hi hj hf hg hc).ok
    same := (testRaw e t hi hj hf hg hc).same }

@[macro_inline] def test (e : FactoryEC u k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.guard u hi hj t.logical) c 0 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Survey.guard g.resource hi hj t.logical) c 0)
    (fun g e => testJob g e t hi hj hf hg hc)
    (Factory.mk u) e

@[macro_inline] def surveyRaw (e : FactoryEC u k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.run u hi hj t.group) c 35 := by
  rw [Survey.run]
  let x : EC (Survey.locate d m I J) c 5 := by emit_ec
  exact EF'.bind (out:=id) (b:=3) (f:=fun a => (Survey.guard u hi hj a).pre .fst)
    ((e.classes t hm hi hf hc).pre x).keep
    (fun v => (e.test v hi hj hf hg hc).pre EC.fst)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def surveyExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Dual.Input d m I J) K) :=
  (surveyRaw e t hm hi hj hf hg hc).run height data

@[noinline, nospecialize] def surveyJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.run guarded.spec.resource hi hj t.group) c 35 :=
  { run := fun height data => surveyExec guarded e t hm hi hj hf hg hc height data
    ok := (surveyRaw e t hm hi hj hf hg hc).ok
    same := (surveyRaw e t hm hi hj hf hg hc).same }

@[macro_inline] def survey (e : FactoryEC u k) (t : Active m) (hm : 0<m)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hf : fee I ≤ 3) (hg : fee J ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Survey.run u hi hj t.group) c 35 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Survey.run g.resource hi hj t.group) c 35)
    (fun g e => surveyJob g e t hm hi hj hf hg hc)
    (Factory.mk u) e

end Rank2.Online.Batch.FactoryEC
