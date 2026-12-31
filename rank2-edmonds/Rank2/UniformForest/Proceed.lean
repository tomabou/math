import Rank2.UniformForest.Resident
import Rank2.UniformForest.GF
import Rank2.OnlineAssets.Program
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


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets

structure Ending (A : Wire) (e : Departure s) (d n : ℕ)
    (q u : Thin.Choice (Fin p)) where
  ref : Link A e d n
  D : Swing e
  w : Code A (Expansion.Columns m p)
  supply : Code A (Supply e q u)

structure Conditions (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) {q u : Thin.Choice (Fin p)}
    (y : Ending A e d n q u) (c a : ℕ) where
  old : Inspect.Files y.ref.old c a
  parcel : EC y.ref.parcel c a
  point : EC y.w c a
  supply : EC y.supply c a
  switched : Reader ((y.ref.task f j he).switch y.w) c a
  frames : Scan.Frames m
  valid : Decoded y.D.H.draft frames
  paid : Budget.Payment y.D.H
  berth : Exterior.BerthData m p
  berthOK : berth.view = y.D.berth

abbrev Proceed (d : ℕ) (e : Departure s) (f : Rates) (j : Design m n p)
    (c a N B : ℕ) :=
  ∀ (A : Wire) (he : s.delay+e.size ≤ j.block) (q u : Thin.Choice (Fin p))
    (z : Guard (Ending A e d n q u)), Conditions f j he z.spec c a →
    GF (z.spec.ref.settle f j he z.spec.D z.spec.w z.spec.supply) viewScene N B
end Rank2.UniformForest.Interior
