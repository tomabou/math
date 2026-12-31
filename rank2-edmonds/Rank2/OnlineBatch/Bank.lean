import Rank2.OnlineBatch.Residual
import Rank2.OnlineBatch.Reader

/-! Reusing a complete pivot bank. Each of the two request tables
and the previous pivot sets are read once per block. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {E I U : Type} [Fintype E] [Fintype I] [Fintype U]
    [Address E] [Address I] [Address U] [Listing E] [Listing I] [Listing U]
    [DecidableEq E] [DecidableEq I] [DecidableEq U] {c s : ℕ}
    {m : MM.Product E I (Fin s)}

@[macro_inline] def bankStart (s : ℕ) (U : Type) [Fintype U] [Address U] [Listing U]
    (hc : fee E+fee I+fee U+16 ≤ c := by decide) :
    EC (Bank.start (E:=E) (I:=I) U s) c (fee U+14) := by emit_ec [@cacheInit]

@[macro_inline] def offerAt (e : EC m c 0) (S T : Reader U (Finset I))
    (J : Slots U (Finset E)) (i : U) (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (Residual.augment m (S.view i) (T.view i) (Slots.view id J i))
      (c+updateFee E I) (3*limit (Fintype.card U)+3*fee I+22) := by
  refine EF'.mono (c:=c+updateFee E I) (a:=limit (Fintype.card U)+
    (limit (Fintype.card U)+(limit (Fintype.card U)+(3*fee I+16+2+1)+1)+1)+1)
    ?_ le_rfl (by omega)
  exact S.access (p:=fun D => Residual.augment m D (T.view i) (Slots.view id J i)) i fun D =>
    T.access (p:=fun F => Residual.augment m D F (Slots.view id J i)) i fun F =>
      EF'.pull (p:=Residual.augment m D F) (v:=id) J i (fun R => augmentAll e D F R hc)

def bankFee (E I U : Type) [Address E] [Address I] [Address U]
    [Listing E] [Listing I] [Listing U] [Fintype U] :=
  4*(fee E+fee I+fee U+limit (Fintype.card U)+32)

@[macro_inline] def bankRollRaw (e : EC m c 0) (S T : Reader U (Finset I))
    (J : Slots U (Finset E)) (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF' (Bank.roll m S.view T.view (Slots.view id J)) (Slots.view id)
      (c+bankFee E I U) (fee U+12) := by
  let t := EF'.manyFrom (q:=fun i => (Residual.augment m (S.view i) (T.view i) (Slots.view id J i)).left
    (Bank.Sheet U E I s)) (f:=id) J
    (fun i => (offerAt e S T J i hc).left _) (by omega)
  exact ((t.pre (EC.pair EC.arg EC.arg)).after (f:=fun _ => .fst)
    (fun _ => EC.fst)).mono (by unfold bankFee updateFee;omega) (by omega)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def bankRollExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (MM.Product E I (Fin s)))
    (e : EC guarded.spec c 0) (S T : Reader U (Finset I))
    (J : Slots U (Finset E)) (hc : 2*fee E+fee I+64 ≤ c)
    (height : K → ℕ) (data : Storage (Bank.Sheet U E I s) K) :=
  (bankRollRaw e S T J hc).run height data

@[noinline, nospecialize] def bankRollJob (guarded : Guard (MM.Product E I (Fin s)))
    (e : EC guarded.spec c 0) (S T : Reader U (Finset I))
    (J : Slots U (Finset E)) (hc : 2*fee E+fee I+64 ≤ c) :
    EF' (Bank.roll guarded.spec S.view T.view (Slots.view id J)) (Slots.view id)
      (c+bankFee E I U) (fee U+12) :=
  { run := fun height data => bankRollExec guarded e S T J hc height data
    ok := (bankRollRaw e S T J hc).ok
    same := (bankRollRaw e S T J hc).same }

@[macro_inline] def bankRoll (e : EC m c 0) (S T : Reader U (Finset I))
    (J : Slots U (Finset E)) (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF' (Bank.roll m S.view T.view (Slots.view id J)) (Slots.view id)
      (c+bankFee E I U) (fee U+12) :=
  Guard.call (P:=fun g : MM.Product E I (Fin s) =>
      EC g c 0 → EF' (Bank.roll g S.view T.view (Slots.view id J)) (Slots.view id)
      (c+bankFee E I U) (fee U+12))
    (fun g e => bankRollJob g e S T J hc)
    (m) e

end Rank2.Online.Batch
