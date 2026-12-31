import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Broadcast
import Rank2.OnlineBatch.Judge

/-! One local forward operation and its representation of the pivot
sets. The numerical kernels do not depend on the label history. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {d m a s c k : ℕ} {B U : Type} [Fintype B] [Address B] [Listing B]
    [DecidableEq B] [Fintype U] [Address U] [Listing U] [DecidableEq U]
    {u : LevelKernels d m a s U}

structure LevelEC (u : LevelKernels d m a s U) (k : ℕ) where
  test : TestEC u.tester k
  compact : SchemeEC u.compact
  product : EC u.product k 0
  unit : Line m → U
  index : unit = u.unit

abbrev Labels (B : Type) [Fintype B] (m : ℕ) := Slots B (Finset (Line m))

def status {I J : Type} (f : I → J) (x : Labels B m × I) :=
  (Slots.view id x.1,f x.2)

structure Device (d m s : ℕ) (T : Type) [Fintype T] where
  {a : ℕ}
  level : LevelKernels d m a s T

@[macro_inline] def LevelEC.processRaw (e : LevelEC u k) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T] (J : Labels B m)
    (hc : k+2*limit m+limit (Fintype.card B)+3*fee T+fee I+2*fee U+fee B+260 ≤ c :=
      by decide) :
    EF' (u.process i G I T (Slots.view id J)) (status id) c (fee B+216) := by
  let q := e.test.judge (c:=c) e.compact i G z hz I T (by omega)
  rw [LevelKernels.process]
  refine EF'.mono (a:=11+(fee B+204)+1) ?_ le_rfl (by omega)
  refine EF'.bind (a:=11) (b:=fee B+204) (view:=id) (q.right _) ?_
  rintro (_|j)
  · dsimp only [id_eq]
    letI := keyed z hz
    letI := keyedList z hz
    have hfee : fee (Line G.card)=3 := by
      change @Listing.fee _ _ (keyedList z hz) + 1 + 1 = 3
      simp only [keyed_fee]
    let v := k+2*limit m+fee U+93
    rw [← e.index,← keyed_eq z hz]
    let j := e.compact.broadcast (e.product.mono (show k ≤ v by unfold v;omega) le_rfl)
      e.unit G (Line G.card) J (by exact Nat.zero_lt_of_lt i.isLt)
      (by unfold v;omega)
    exact (j.map (out:=status id) (f:=fun J' => (J',(none : Option I)))
      (fun J' => (J',none)) (fun _ => rfl)).mono
      (by unfold sendFee v;change _+ (3*3+fee U+2*1+0+52)+_+_+_ ≤ _;omega) (by omega)
  · dsimp only [id_eq]
    exact (EF'.exec (view:=status id) EC.fst (J,some j)).mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def LevelEC.processExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Device d m s U))
    (e : LevelEC guarded.spec.level k) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T] (J : Labels B m)
    (hc : k+2*limit m+limit (Fintype.card B)+3*fee T+fee I+2*fee U+fee B+260 ≤ c)
    (height : K → ℕ) (data : Storage (Both (Bank.Layer B U m s) (MarkedTask d m G.card I T)) K) :=
  (LevelEC.processRaw e i G z hz I T J hc).run height data

@[noinline, nospecialize] def LevelEC.processJob (guarded : Guard (Device d m s U))
    (e : LevelEC guarded.spec.level k) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T] (J : Labels B m)
    (hc : k+2*limit m+limit (Fintype.card B)+3*fee T+fee I+2*fee U+fee B+260 ≤ c) :
    EF' (guarded.spec.level.process i G I T (Slots.view id J)) (status id) c (fee B+216) :=
  { run := fun height data => LevelEC.processExec guarded e i G z hz I T J hc height data
    ok := (LevelEC.processRaw e i G z hz I T J hc).ok
    same := (LevelEC.processRaw e i G z hz I T J hc).same }

@[macro_inline] def LevelEC.process (e : LevelEC u k) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T] (J : Labels B m)
    (hc : k+2*limit m+limit (Fintype.card B)+3*fee T+fee I+2*fee U+fee B+260 ≤ c :=
      by decide) :
    EF' (u.process i G I T (Slots.view id J)) (status id) c (fee B+216) :=
  Guard.call (P:=fun g : Device d m s U =>
      LevelEC g.level k → EF' (g.level.process i G I T (Slots.view id J)) (status id) c (fee B+216))
    (fun g e => LevelEC.processJob g e i G z hz I T J hc)
    (Device.mk u) e

end Rank2.Online.Batch
