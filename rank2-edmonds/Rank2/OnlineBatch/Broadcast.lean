import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Review

/-! Register the columns of a small panel and broadcast them to all
residual dictionaries. The index of the unit column is supplied as a
fixed injection by the enclosing kernel. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Bank
variable {m N w H D s c : ℕ} {u : Scheme N w H D} {G : Finset (Fin m)}
    {B I U : Type} [Fintype B] [Address B] [Listing B] [DecidableEq B]
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype U] [Address U] [Listing U] [DecidableEq U]
    {r : MM.Product (Line m) I (Fin s)}

abbrev FirstWire (B I : Type) (m s : ℕ) (G : Finset (Fin m)) (U : Type) :=
  Both (Layer B I m s) (Mat (Line G.card) U)

structure Dispatch (m s : ℕ) (I : Type) [Fintype I] where
  kernel : Kernel
  prod : MM.Product (Line m) I (Fin s)

@[macro_inline] def SchemeEC.broadcastRaw (f : SchemeEC u) (e : EC r c 0) (δ : Line m → I)
    (G : Finset (Fin m)) (U : Type) [Fintype U] [Address U] [Listing U] [DecidableEq U]
    (J : Slots B (Finset (Line m))) (hm : 0<m)
    (hc : 2*limit m+3*fee U+fee I+84 ≤ c := by decide) :
    EF' (Bank.send u r δ G U (Slots.view id J)) (Slots.view id)
      (c+sendFee (Line m) I 1 0+limit (Fintype.card B)+fee B+20)
      (fee U+fee B+200) := by
  let e₀ := ((f.enroll (c:=c) G U (by omega)).right (Sheet B (Line m) I s)).pre
    (f:=.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd))
    ((EC.fst.seq EC.fst).pair ((EC.fst.seq EC.snd).pair EC.snd))
  let a := 9+1+(1+1+(fee U+142)+1+1+(5+1)+1)+1
  let b := 5+1+(1+fee B+1+1)+1+1+(9+1)+1
  unfold Bank.send
  refine EF'.mono (a:=a+b+1) ?_ le_rfl (by unfold a b;omega)
  refine EF'.bind (a:=a) (b:=b) (e₀.mono (by omega) le_rfl) ?_
  rintro ⟨t,F⟩
  let h := (Panel.lifted (c:=c) t U (by omega)).install e δ F J
    (by rw [line_size];omega) (by change 2*3+fee I+(limit m+1)+68 ≤ c;omega)
  exact h.fixed (EC.fst.pair (EC.snd.seq EC.snd))
    ((EC.snd.seq EC.fst).pair ((EC.fst.seq EC.snd).seq EC.fst))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def SchemeEC.broadcastExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Dispatch m s I))
    (f : SchemeEC guarded.spec.kernel.scheme) (e : EC guarded.spec.prod c 0) (δ : Line m → I)
    (G : Finset (Fin m)) (U : Type) [Fintype U] [Address U] [Listing U] [DecidableEq U]
    (J : Slots B (Finset (Line m))) (hm : 0<m)
    (hc : 2*limit m+3*fee U+fee I+84 ≤ c)
    (height : K → ℕ) (data : Storage (FirstWire B I m s G U) K) :=
  (SchemeEC.broadcastRaw f e δ G U J hm hc).run height data

@[noinline, nospecialize] def SchemeEC.broadcastJob (guarded : Guard (Dispatch m s I))
    (f : SchemeEC guarded.spec.kernel.scheme) (e : EC guarded.spec.prod c 0) (δ : Line m → I)
    (G : Finset (Fin m)) (U : Type) [Fintype U] [Address U] [Listing U] [DecidableEq U]
    (J : Slots B (Finset (Line m))) (hm : 0<m)
    (hc : 2*limit m+3*fee U+fee I+84 ≤ c) :
    EF' (Bank.send guarded.spec.kernel.scheme guarded.spec.prod δ G U (Slots.view id J)) (Slots.view id)
      (c+sendFee (Line m) I 1 0+limit (Fintype.card B)+fee B+20)
      (fee U+fee B+200) :=
  { run := fun height data => SchemeEC.broadcastExec guarded f e δ G U J hm hc height data
    ok := (SchemeEC.broadcastRaw f e δ G U J hm hc).ok
    same := (SchemeEC.broadcastRaw f e δ G U J hm hc).same }

@[macro_inline] def SchemeEC.broadcast (f : SchemeEC u) (e : EC r c 0) (δ : Line m → I)
    (G : Finset (Fin m)) (U : Type) [Fintype U] [Address U] [Listing U] [DecidableEq U]
    (J : Slots B (Finset (Line m))) (hm : 0<m)
    (hc : 2*limit m+3*fee U+fee I+84 ≤ c := by decide) :
    EF' (Bank.send u r δ G U (Slots.view id J)) (Slots.view id)
      (c+sendFee (Line m) I 1 0+limit (Fintype.card B)+fee B+20)
      (fee U+fee B+200) :=
  Guard.call (P:=fun g : Dispatch m s I =>
      SchemeEC g.kernel.scheme → EC g.prod c 0 → EF' (Bank.send g.kernel.scheme g.prod δ G U (Slots.view id J)) (Slots.view id)
      (c+sendFee (Line m) I 1 0+limit (Fintype.card B)+fee B+20)
      (fee U+fee B+200))
    (fun g f e => SchemeEC.broadcastJob g f e δ G U J hm hc)
    (Dispatch.mk (Kernel.mk u) r) f e

end Rank2.Online.Batch
