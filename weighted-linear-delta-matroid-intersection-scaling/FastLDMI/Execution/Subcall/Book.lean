import FastLDMI.Execution.Subcall.Mounted
import FastLDMI.Execution.Subcall.Moves

/-! # Table of the eleven concrete translations, selected before execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete
variable [Field K] [DecidableEq K] {data : Label m i}

structure Book (p : Bank m i K) where
  upper : Upper p.high
  moves : Moves p.motion

namespace Book
variable {g : Hardware} (v : g.Valid)

def mounted (P : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (r : Finder.Tied.Source K) :
    Book (P.controller h s (g.equipment v h r)) :=
  ⟨device g v h r,convoy g.kernels h⟩

def installed (P : Program) (h : Geometry m i N u data) (s : Margin.Settings) :
    Book (P.controller h s (Concrete.build v K N m i u data h).1) := by
  rw [Concrete.build,Nat.strongRecOn_eq]
  exact mounted v P h s _

def selected (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Book ((g.program v).selected K n x y) :=
  installed v (g.program v) (shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out

open Blocking.Tree.BandInput.Swift (Reader)
def compiledBook {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid} (a : Settings ω q h)
    (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Book ((compiled a).selected K n x y) :=
  selected a.property K n x y

def harvest (p : Bank m i K) :
    Translation (Harvest.Code.task (K:=K) p.cfg.both p.cfg.right m) :=
  Translation.decode (Harvest.Code.run p.cfg.both p.cfg.right m)

def prepare (p : Bank m i K) (w : Fin i → ℤ) :
    Translation (Tier.Tail.prepare p.cfg p.pricer w p.base p.power) :=
  Translation.growth (Pages.fixed p.cfg p.pricer w) p.base p.power

end Book

end
end FastLDMI.Subcalls
