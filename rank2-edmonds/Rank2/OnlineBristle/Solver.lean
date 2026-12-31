import Rank2.OnlineBristle.Pure

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Address I] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {h p G : ℕ} {D ε : ℝ} {P : ℕ[X]} {C : UniformMM.Config} {M : Matrix I (Line m) K}
    {y : Bank A I (Line m)}

variable [Listing I]

@[macro_inline] def panel (hy : ∀ i j, EC (y i j) c a) (hi : Listing.fee I ≤ 64)
    (hc : a+128 ≤ c) :
    EC (matrix y) c 128 :=
  (EC.tab (fun i => EC.tab (hy i) (by have hh : Listing.fee (Line m) = 3 := rfl;omega))
    (by have hh : Listing.fee (Line m) = 3 := rfl;omega)).up (by omega)

@[noinline,nospecialize] def positiveJob (C : UniformMM.Config)
    (g : Guard (Bank A I (Line m))) (n : ℕ)
    (hy : ∀ i j, EC (g.spec i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+128 ≤ c) :
    FF (identify (solver C n I (Line m)) (matrix g.spec)) c 2048 := by
  have hj : Listing.fee (Line m) ≤ 64 := by change 3 ≤ 64;decide
  exact (identifyRaw hi hj ((solverEC C n I (Line m) hi hj).mono hc le_rfl)
    (panel hy hi ha) hc).mono le_rfl (by decide)

@[noinline,nospecialize] def selectJob (C : UniformMM.Config)
    (g : Guard (Bank A I (Line m))) (n : ℕ)
    (hy : ∀ i j, EC (g.spec i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+128 ≤ c) :
    FF (select C n g.spec) c 2048 := by
  unfold select
  split
  · exact positiveJob C g n hy hi hc ha
  exact (FF'.label (view:=id) (⟨0,Fin.elim0,fun i => Fin.elim0 i⟩ : Thin.Choice (Line m))).mono
    le_rfl (by decide)

@[macro_inline] def guardedSelect (C : UniformMM.Config) (n : ℕ) (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+128 ≤ c) :
    FF (select C n y) c 2048 :=
  Guard.call (P:=fun y : Bank A I (Line m) =>
    ∀ n, (∀ i j, EC (y i j) c a) → Listing.fee I ≤ 64 → basisCost ≤ c →
      a+128 ≤ c → FF (select C n y) c 2048)
    (selectJob C) y n hy hi hc ha

end Rank2.OnlineBristle


