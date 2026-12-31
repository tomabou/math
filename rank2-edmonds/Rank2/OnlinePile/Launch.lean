import Rank2.OnlinePile.Revisit

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
variable {D : Depot A m (Channel p) Unit} {x : UniformForest.Road m} {V : Support m}

open Circuit.Job

@[macro_inline] def openBatch (f : Runner E c) (z : EC Z c t) (e : Accessor D c t)
    (l : Rules m p) (u : ℕ) (j : Jobs A m p c t)
    (hx : x.Fits (footprint (Jobs.view j))) (r : Rules m p) (hr : r = tests (Jobs.view j))
    (hn : 0 < n) (hc : 5100+2*t ≤ c) :
    EC (Retry.launch E n u Z D l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t) := by
  have hs : c+1 ≤ charge c (t+2) n+1 := by unfold charge;omega
  have v := e.openAt (footprint (Jobs.view j)) (by omega)
  have ht := revisit (B:=Both (Mat (Line m) (Line (count (footprint (Jobs.view j)))))
      (Mat (Line (count (footprint (Jobs.view j)))) (Palette.East m (Channel p)))) f z j hx v hn hc
  have h₁ := v.foldAny (A:=Both A (Both (Mat (Line m) (Line (count (footprint (Jobs.view j)))))
      (Mat (Line (count (footprint (Jobs.view j)))) (Palette.East m (Channel p))))) hx (EC.fst.seq z) f u l r
    (v.center.mono (Nat.le_of_succ_le hs) le_rfl) ht (by omega) hs
  exact (((e.showAt.access hx).mono (Nat.le_of_succ_le hs) le_rfl).keep h₁).up
    (by omega) |>.adjust (by rw [hr];rfl)

@[noinline,nospecialize] def openingEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (f : Runner E₀.spec c) (z : EC Z₀.spec c t)
    (e : Accessor D₀.spec c t) (l : Rules m p) (u : ℕ) (j : Jobs A m p c t) (x : UniformForest.Road m)
    (hx : x.Fits (footprint (Jobs.view j))) (r : Rules m p) (hr : r = tests (Jobs.view j)) (n : ℕ)
    (hn : 0 < n) (hc : 5100+2*t ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (openBatch f z e l u j hx r hr hn hc).run hh xx

@[noinline,nospecialize] def opening (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (f : Runner E₀.spec c) (z : EC Z₀.spec c t)
    (e : Accessor D₀.spec c t) (l : Rules m p) (u : ℕ) (j : Jobs A m p c t) (x : UniformForest.Road m)
    (hx : x.Fits (footprint (Jobs.view j))) (r : Rules m p) (hr : r = tests (Jobs.view j)) (n : ℕ)
    (hn : 0 < n) (hc : 5100+2*t ≤ c) :
    EC (Retry.launch E₀.spec n u Z₀.spec D₀.spec l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t) where
  run hh xx := openingEval E₀ Z₀ D₀ f z e l u j x hx r hr n hn hc hh xx
  ok := fun hh _ _ hrep => (openBatch f z e l u j hx r hr hn hc).ok hh hrep
  same := fun hh ll xx => (openBatch f z e l u j hx r hr hn hc).same hh ll xx

@[macro_inline] def openRun (f : Runner E c) (z : EC Z c t) (e : Accessor D c t) (l : Rules m p)
    (u : ℕ) (j : Jobs A m p c t) (x : UniformForest.Road m) (hx : x.Fits (footprint (Jobs.view j)))
    (r : Rules m p) (hr : r = tests (Jobs.view j)) (n : ℕ) (hn : 0 < n) (hc : 5100+2*t ≤ c) :
    EC (Retry.launch E n u Z D l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t) :=
  Guard.call (P:=fun E => Runner E c → EC (Retry.launch E n u Z D l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t))
    (fun E₀ f => Guard.call (P:=fun Z => EC Z c t → EC (Retry.launch E₀.spec n u Z D l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t))
    (fun Z₀ z => Guard.call (P:=fun D => Accessor D c t → EC (Retry.launch E₀.spec n u Z₀.spec D l (Jobs.view j)) (charge c (t+2) n+1) (20000+7*t))
    (fun D₀ e => opening E₀ Z₀ D₀ f z e l u j x hx r hr n hn hc) D e) Z z) E f

end Rank2.OnlinePile

