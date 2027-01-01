import FastLDMI.Global.Spiral.Invocation
import FastLDMI.Global.Marked.Main
import FastLDMI.Summit.Series

/-! # One set of dimension profiles for all recursive levels -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


structure RatesList where
  fan : ℕ → ℕ
  choice : ℕ → ℕ
  base : ℕ → ℕ
  energy : ℕ → ℕ
  cache : ℕ → ℕ
  reserve : ℕ → ℕ
  move : ℕ → ℕ

variable {g : RatesList}

structure Charges (q : Arithmetic ε) (g : RatesList) : Prop where
  root : Series g.choice ε
  base : Series g.base ε
  energy : Series g.energy ε
  cache : Series g.cache ε
  reserve : Series g.reserve ε
  move : Series g.move ε

def ceiling (g : RatesList) (n : ℕ) := g.cache n + (g.choice n + 1)

def table (q : Arithmetic ε) (g : RatesList) : ScaleFees where
  observe N := Marked.price (Marked.rate q g.base (ceiling g) N)
  energy N := g.energy N+g.reserve N
  move := g.move
  lift := q.liftPrice

theorem table_cost (r : Charges q g) : (table q g).Grows ε := by
  have h := r.cache.together (r.root.constant 1)
  have b := Marked.rated q r.base h
  exact ⟨(b.factor 6).factor 1024,r.energy.together r.reserve,r.move,q.lift_ok⟩

end
end FastLDMI.Global.Spiral
