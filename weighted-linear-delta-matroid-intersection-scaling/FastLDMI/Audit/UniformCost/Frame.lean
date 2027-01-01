import FastLDMI.Global.Spiral.Recursion
import FastLDMI.Audit.UniformCost.Envelope

/-! # Choosing all schedules before either root solver is supplied

The equations in `Frame` reproduce the numerical formulas of the recursive
analysis without taking a catalog, a compiler, a logger or an array of costs
observed on an execution. The data are used only to certify a fixed bound. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.UniformCost
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
open Global.Finder Global.Spiral Global.Cache.SizePlan

variable {a ε C : ℝ} {service : ℕ → ℕ}

/-- The weighted service clause with its rate specified *in advance*. -/
def WeightedAt (p : Tied.Compiler) (service : ℕ → ℕ) : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
      (ι : V ≃ Fin (Fintype.card V)) (N hstar c : ℕ), 0 < N → Fintype.card V ≤ N →
      ∀ s : Tied.Source K, s.Legal N hstar (pitch N) c →
      ∀ a, a ≤ hstar → a ≤ Fintype.card V →
        Tied.Verified (p.task V K ι N s a) N (service N) c

structure Frame (a : ℝ) where
  q : Arithmetic a
  menu : MM.Bank
  constant : ℝ
  product : ℕ → ℕ
  service : ℕ → ℕ
  lift : ℕ → ℕ
  pivot : ℕ → ℕ
  energy : ℕ → ℕ
  pos : 0 < constant
  grid : Series product a
  tie : Series service a
  travel : Series lift a
  rise : Series pivot a
  funds : Series energy a
  grid_ok : ∀ N, Platter.Grid.Program menu N (product N)
  pivot_ok : ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data), ∃ e, e ≤ pivot N*N*data.M ∧
      Marked.Handles (Summit.positive q.kernels K m i N u data h) N data.M
        (largeLimit N) (energy N) e
  move_ok : ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data),
      let p := Gliding.Convoy.program q.kernels K m i N u data h
      Global.Motion.Widths p data (List.finRange m) N u (lift N) ∧
      Global.Motion.Travel p data (List.finRange m) N u (lift N)

namespace Frame

theorem exists_for (h : 0 < a) (c : 0 < C) (t : Series service a) :
    ∃ w : Frame a, w.constant = C ∧ w.service = service := by
  obtain ⟨m,b,r,d,e,k⟩ := MM.matrix_kernels h
  let q : Arithmetic a := ⟨m,b,r,d,e,k⟩
  obtain ⟨B,f,u,v⟩ := Platter.Grid.available h
  obtain ⟨l,z,y⟩ := Gliding.Convoy.valid q
  obtain ⟨p,u₀,w₀,x,o⟩ := Summit.valid q
  exact ⟨⟨q,B,C,f,service,l,p,u₀,c,u,t,z,w₀,x,v,o,y⟩,rfl,rfl⟩

variable (w : Frame a)

def point (active : Bool) : ℕ → ℕ :=
  Platter.price w.q w.constant active fan w.product w.service

def bands : RatesList :=
  ⟨fan,w.point true,w.pivot,w.energy,annual w.q,levy w.q,w.lift⟩

def base : ScaleFees where
  observe n := (table w.q w.bands).observe n+2100
  energy := (table w.q w.bands).energy
  move := (table w.q w.bands).move
  lift := (table w.q w.bands).lift

def multiplier (B : ℕ) :=
  (∑ i ∈ range (B+1), w.point false i * Platter.discount i 0) + 2

def fees (B : ℕ) := enlarged w.base (w.multiplier B)

theorem charges : Charges w.q w.bands :=
  ⟨Platter.price_ok w.q w.pos fan_series w.grid w.tie,w.rise,w.funds,
    annual_series w.q,levy_series w.q,w.travel⟩

theorem base_grows : w.base.Grows a := by
  have g := table_cost w.charges
  exact ⟨g.observe.constant 2100,g.energy,g.move,g.lift⟩

theorem grows (B : ℕ) : (w.fees B).Grows a :=
  Spiral.grows w.base_grows (w.multiplier B)

variable {r : Compressed.Catalog} {t : Tied.Compiler}

def plan (t : Tied.Compiler) (o : Compressed.Uniform r w.constant a) : Blueprint a :=
  ⟨w.q,w.menu,r,t,w.constant,o⟩

def bounds (o : Compressed.Uniform r w.constant a) (h : WeightedAt t w.service) :
    Bounds (w.plan t o) :=
  ⟨w.product,w.service,w.lift,w.pivot,w.energy,w.grid,w.tie,w.travel,w.rise,w.funds,
    w.grid_ok,h,w.pivot_ok,w.move_ok⟩

theorem fees_eq (o : Compressed.Uniform r w.constant a) (h : WeightedAt t w.service)
    (B : ℕ) :
    Spiral.fees (w.bounds o h) B = w.fees B := rfl

end Frame

end
end FastLDMI.UniformCost
