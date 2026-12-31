import Rank2.OnlineLocal.Guard
import Rank2.OnlineBatch.Size
import Rank2.OnlineLocal.ToolsPlan

/-! Online bordered tests on selected column sets. Their bounds are
shared by all possible control histories at a given size. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Polynomial OnlineLocal.Border
variable {d M r m c b : ℕ} {P : ℕ[X]} {q : Tester d M r P}

structure TestEC (q : Tester d M r P) (c : ℕ) where
  test : ∀ (m : ℕ) (T : Type) [Address T] (D : Measured T),
    EC (q.build m D.items) c 32

theorem testers {f : ToolsPlan} (h : OnlineLocal.Border.Rated f)
    (e : OnlineLocal.Border.Executes f c b) :
    ∃ l r P, ∀ d M, l*(width M)^2 ≤ d →
      ∃ q : Tester d M r P, Nonempty (TestEC q (c+512)) := by
  obtain ⟨l,r,P,ht⟩ := h.tests
  refine ⟨l,r,P,?_⟩
  intro d M hd
  let q : Tester d M r P := ⟨fun m T _ _ => tested (f d m) T,
    fun m T _ _ hm => ht d m
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_left hm 1) _)).trans hd) T⟩
  exact ⟨q,⟨⟨fun m T _ D => e.test d m D.items D.size
    ((D.exact).trans (Fintype.card_coe _).symm) le_rfl⟩⟩⟩

variable {k : ℕ} {T : Type} [Fintype T] [Address T] [Listing T] [DecidableEq T]

structure TestPack (d M : ℕ) where
  {r : ℕ}
  {P : ℕ[X]}
  tests : Tester d M r P

@[macro_inline] def TestEC.findUnderRaw (e : TestEC q k) (he : k ≤ c)
    (hc : 3*fee T+32 ≤ c := by decide) :
    EF (q.find (m:=m) (T:=T)) c (fee T+80) := by
  let t := selectSized (I:=Line m) (T:=T) (c:=c-2)
    (by change 3*fee T+2*3+16 ≤ _;omega)
  let u := t.mono (show c-2+2 ≤ c by omega)
    (show fee (Line m)+fee T+13 ≤ fee T+16 by change 3+fee T+13 ≤ _;omega)
  let v := u.runOn (W:=Tester.Input d m T) (f:=Code.seq (.snd (A:=Point d)) .snd) (EC.snd.seq EC.snd)
  refine EF'.mono (a:=(3+1+(fee T+16)+1+1+2+1)+52+1) ?_ le_rfl (by omega)
  have h : ∀ D : Measured T, EF (Flow.exec (Code.seq
      (.pair (.fst (B:=Both (Mat (Line m) (Line m)) (Mat (Line m) T)))
        (.pair (.seq .snd .fst) (.seq (.seq .snd .snd)
          (Code.getRows id ((↑) : D.items → T))))) (q.build m D.items)) D.items) c 52 := by
    intro D
    let t := (e.test m T D).mono he le_rfl
    refine EF.exec (EC.seq (a:=18) ?_ t) _
    emit_ec
  exact EF'.bind (p:=((Dense.shrink (I:=Line m) (T:=T)).map id).runOn
    (Code.seq (.snd (A:=Point d)) (.snd (A:=Mat (Line m) (Line m)))))
    (a:=3+1+(fee T+16)+1+1+2+1) (b:=52) (view:=Measured.items) (f:=fun D : Finset T => .exec (.seq (.pair .fst (.pair (.seq .snd .fst)
    (.seq (.seq .snd .snd) (Code.getRows id ((↑) : D → T))))) (q.build m D)) D)
    (out:=id) v h

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def TestEC.findUnderExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (TestPack d M))
    (e : TestEC guarded.spec.tests k) (he : k ≤ c)
    (hc : 3*fee T+32 ≤ c)
    (height : K → ℕ) (data : Storage (Tester.Input d m T) K) :=
  (TestEC.findUnderRaw e he hc).run height data

@[noinline, nospecialize] def TestEC.findUnderJob (guarded : Guard (TestPack d M))
    (e : TestEC guarded.spec.tests k) (he : k ≤ c)
    (hc : 3*fee T+32 ≤ c) :
    EF (guarded.spec.tests.find (m:=m) (T:=T)) c (fee T+80) :=
  { run := fun height data => TestEC.findUnderExec guarded e he hc height data
    ok := (TestEC.findUnderRaw e he hc).ok
    same := (TestEC.findUnderRaw e he hc).same }

@[macro_inline] def TestEC.findUnder (e : TestEC q k) (he : k ≤ c)
    (hc : 3*fee T+32 ≤ c := by decide) :
    EF (q.find (m:=m) (T:=T)) c (fee T+80) :=
  Guard.call (P:=fun g : TestPack d M =>
      TestEC g.tests k → EF (g.tests.find (m:=m) (T:=T)) c (fee T+80))
    (fun g e => TestEC.findUnderJob g e he hc)
    (TestPack.mk q) e


end Rank2.Online.Batch
