import FastLDMI.Audit.Sites.Answer
import FastLDMI.Arms.TJ.BuildMany.Bake

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable [Fintype V] [DecidableEq K] {D : Finset V} {u : V → V} {x : V}
    {N : List (Bundle V K)} {xs l : List V} {C : V → V → K}
    {y : Many.Extended.Reply V K}

inductive BakeRows (xs : List V) (D : Finset V) (u : V → V)
    (x : V) (l : List V) (p : Measured (PanelData V K (x::l) n)) :
    Many.Extended.Reply V K → ℕ → Prop
  | run {W mask q} :
      TJ.Queue.Generate (BuildMany.order (x::l) n) p.result.source p.result.tab.sources
        p.result.tab.transit (BuildMany.pin x l) p.result.tab.tags p.result.tab.allowed W mask q →
      BakeRows xs D u x l p
        (answerRows xs xs.toFinset D u (BuildMany.axisOf (x::l)) (BuildMany.order (x::l) n)
          p.result.source p.result.tab.sources p.result.tab.transit p.result.entries W mask)
        (p.time+q+BuildMany.installFee)

theorem bake_iff (v : Ready d xs) (w : Ordered d N) :
    BuildMany.Bake d xs.toFinset D u x l (blocks N)
      (BuildMany.panel d B xs.toFinset D u x l C (blocks N) n) y m ↔
    BakeRows xs D u x l (panelRows B xs.toFinset D u x l C N n) y m := by
  rw [panel_exact w]
  constructor
  · intro z
    cases z with
    | run g =>
      rw [← answer_exact v]
      exact .run g
  intro z
  cases z with
  | run g =>
    dsimp only
    rw [answer_exact v]
    exact .run g

end

end FastLDMI.Audit.Sites
