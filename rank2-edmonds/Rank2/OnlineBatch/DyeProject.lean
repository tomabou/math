import Rank2.OnlineBatch.DyeColour
import Rank2.Large.Colour

/-! All contractions share one fixed inversion and multiplication formula.
Only the requested rows and columns are enumerated. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

open Assemble

@[noinline, nospecialize] def quotient (q : ℕ) (F : Finset E)
    (hc : fee I+fee E+12 ≤ c := by decide) :
    EC (projectorAt (I:=I) q F).code c (3*fee I+14) := by
  have h : fee F = 1 := rfl
  let t : EC (Projector.take (I:=I) F) c (fee I+1) := by
    refine EC.tab (a:=fee F+1) (fun i => EC.tab (a:=0)
      (fun j => ?_) (by omega)) (by omega)
    emit_ec
  let s : EC (projectorAt (I:=I) q F).solve c 0 :=
    Ordinal.gauss Ordinal.block (q^403) (by omega)
  let a : EC (projectorAt (I:=I) q F).pre c 0 :=
    Ordinal.mul Ordinal.block (q^403) (by omega)
  let b : EC (projectorAt (I:=I) q F).post c 0 :=
    Ordinal.mul Ordinal.block (q^403) (by omega)
  let v : EC (Code.minusM (I:=I) (J:=E)) c (fee I+1) := by emit_ec
  let u := t.seq (s.seq EC.snd)
  let y := (u.pair EC.arg).seq a
  let z := (t.pair y).seq b
  exact ((EC.arg.pair z).seq v).mono le_rfl (by omega)

@[noinline, nospecialize] def inQuotient (q n : ℕ) (F S : Finset E) (he : 0<Fintype.card E)
    (hc : 6*charge n I E ≤ c := by decide) :
    EF' (Assemble.inQuotient (catalogAt (I:=I) q) F S n) bands c
      (4*fee I+2*fee E+71) := by
  have h := hc
  unfold charge at h
  exact ((sample q n S he hc).runOn (quotient q F (by omega))).mono le_rfl (by omega)

end Rank2.Online.Batch.Dye
