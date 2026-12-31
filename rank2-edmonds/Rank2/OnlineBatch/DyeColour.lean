import Rank2.Large.ReproColours
import Rank2.OnlineBatch.DyePick
import Rank2.OnlineBatch.DyePass
import Rank2.Large.Colour

/-! The coloring engine is generated directly from the thin product
formula. No family of precomputed solvers for individual roots is required. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

@[noinline, nospecialize] def prepare (n s : ℕ) (hc : fee I+fee E+16 ≤ c := by decide) :
    EC (Paint.prepare (I:=I) (E:=E) n s) c (fee I+16) := by
  have ht : fee (Slot n I)=1+fee I+1 := rfl
  have hr : fee (Fin n × I)=1+fee I+1 := rfl
  refine EC.mono (a:=fee (Slot n I)+1+12+1) ?_ le_rfl (by omega)
  refine EC.seq (a:=fee (Slot n I)+1) (b:=12) ?_ (cacheInit s (by omega))
  exact EC.tab (a:=fee E+1) (fun i => EC.tab (a:=0)
    (fun j => by emit_ec) (by omega)) (by omega)

@[macro_inline] def colour {u : Engine n I E s} (e : EC u k 0)
    (S : Finset E) (f g η : ℕ) (he : 0<Fintype.card E)
    (hc : k+5*charge n I E ≤ c := by decide) :
    EF' (Paint.colour u S f g η) bands c (fee I+2*fee E+47) := by
  have h := hc
  unfold charge at h
  rw [Paint.colour]
  refine EF'.mono (a:=fee I+16+1+(3+(2*fee E+25)+1)+1)
    ?_ le_rfl (by omega)
  refine EF'.bind (a:=fee I+16+1) (b:=3+(2*fee E+25)+1)
    (EF.exec (prepare n s (by omega)) ()) ?_
  intro _
  refine EF'.bind (a:=3) (b:=2*fee E+25) (paint e S f g he hc) ?_
  exact fun w => pick S w.1 w.2.1 (f+g) η (by unfold charge;omega)

@[noinline, nospecialize] def sample (q n : ℕ) (S : Finset E) (he : 0<Fintype.card E)
    (hc : 6*charge n I E ≤ c := by decide) :
    EF' (Paint.solverAt (I:=I) q n S) bands c (fee I+2*fee E+51) := by
  unfold charge at hc
  have h : fee (Slot n I)=1+fee I+1 := rfl
  let k := 8+fee (Slot n I)+fee E+1
  let e : EC (engineAt (I:=I) (E:=E) q n) k 0 :=
    Ordinal.mul Ordinal.short (q^403) le_rfl
  rw [Paint.solverAt]
  exact (colour (c:=c) e S (q^56) (q^112) (2*q^288) he (by unfold k charge;omega)).ignoreOutput

end Rank2.Online.Batch.Dye
