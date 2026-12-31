import Rank2.UniformForest.BudgetAssemble
import Rank2.OnlineRename.Ready
import Rank2.OnlineCache.Stages
import Rank2.Forest.SettlePost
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


structure Resident (s : Lane m p) where
  files : Protect.Files s
  origin : Budget.Origin s
  depth : ℕ
  held : depth = s.delay
  rows : Indexed s.I s.keyI
  cols : Indexed s.J s.keyJ
  column : Columns s.e
  finalMap : s.J → Fin p
  finalOK : finalMap = s.r
  ready : OnlineStrips.Ready s.cover
  cloth : Wire
  clothOK : cloth = s.cover.wire
  leftFee : fee rows = 1
  rightFee : fee cols = 1
  leftSpan : Address.span s.I ≤ width m
  rightSpan : Address.span s.J ≤ width m
  first : Fintype.card s.I ≤ width m
  second : Fintype.card s.J ≤ width m
  checked : s.delay ≤ width m

structure Guest (m p : ℕ) where
  lane : Guard (Lane m p)
  card : Resident lane.spec

abbrev VisitState (m p : ℕ) := Exterior.BerthData m p ⊕ Guest m p

noncomputable def viewScene : VisitState m p → Scene m p
  | .inl u => .reset u.view
  | .inr v => .run v.lane.spec
end Rank2.UniformForest.Interior
