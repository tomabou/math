import Rank2.UniformForest.BudgetSupply
import Rank2.Forest.Stretch
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

open OnlineFeed
variable {J T : Type}

variable {W : Memory m p}
open Charge


open Contribution

@[macro_inline] def row (z : Code A (Mat (Line m) (Line m)))
    (hz : EC z c b) (hc : b+1 ≤ c) (i j : Line m) :
    EC (Code.get z i j) c 2 :=
  ((hz.atIdx i hc).atIdx j (by omega)).mono le_rfl (by decide)

@[macro_inline] def assemble (prior : Origin s) (u : Layout s.Y) (v : Layout D.Z)
    (x : TransferSet D)
    {z : Code A (Mat (Line m) (Line m))} {y : Code A (Swing.Duo m)}
    {q : Code A (Mat (Line k) (Line m))}
    (hz : EC z c b) (hy : EC y c a) (hq : EC q c t) (hc : a+b+t+8 ≤ c) :
    Source (Contribution.read (Z:=D.Z) s.tracks D.home e.flight.changes
      (Code.get z) (.seq y .fst) (.seq y .snd) (Code.get q)) c 2 := by
  unfold Contribution.read
  refine Source.append (project u (hy.seq EC.fst)
    (fun i j => (hq.atIdx i (by omega)).atIdx j (by omega)) (by omega)) ?_
  refine Source.append (x.added.bank
    (fun i j l => row z hz (by omega) ((x.added.tag i).val,j) l)) ?_
  refine Source.append (x.added.bank
    (fun i j l => shiftedUnit A (by omega) ((x.added.tag i).val,j) l)) ?_
  refine Source.append (x.lifted.bank
    (fun i j l => row z hz (by omega) ((x.lifted.tag i).val,j) l)) ?_
  refine Source.append (through prior.start x.earlier.valid.extra hz (by omega)) ?_
  exact Source.append (owned u x.old.valid (hy.seq EC.fst) (by omega))
    (owned v x.new.valid (hy.seq EC.snd) (by omega))

end Budget
end Rank2.UniformForest.Interior

