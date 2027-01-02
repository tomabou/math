import NR53.TieLabOuterPass

/-! Middle-band solver with a uniform physical program and explicit numerical bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}

structure Call (F : Type) [Field F] [DecidableEq F] where
  x : Launch.Task F
  c : Fin x.1.pairs → ℤ
  u : ℕ
  N : ℕ
  b : Board F
  mid : Middle x c u N b
  boundedArea : ∀ Y cnt, Snapshot.Prefix x.1.matrix c (view x b) Y cnt →
    cnt.area + (cnt.added+cnt.removed) ≤ 15000*x.1.rows*logFactor x.1.rows

def Call.read (i : Call F) := input i.x i.u i.b

structure Solver (F : Type) [Field F] [DecidableEq F] (δ : ℝ) where
  H : ℕ
  e : ℕ
  p : ℝ
  q : ℝ
  opening : ℕ → ℕ → ℝ
  repair : ℕ → ℕ → ℝ
  out : Call F → Board F
  bill : Call F → ℝ
  space : 0 < H
  open_pos : 0 ≤ p
  fix_pos : 0 ≤ q
  first : ∀ i : Call F, 0 ≤ opening i.u i.N ∧
    opening i.u i.N ≤ p * Period.Stock.Meter.price δ i.u (H*i.N) 15 e
  second : ∀ i : Call F, 0 ≤ repair i.u i.N ∧
    repair i.u i.N ≤ q * Period.Stock.Meter.price δ i.u (H*i.N) 16 e
  correct : ∀ i : Call F, Result i.x i.c i.u i.N (H*i.N) δ
    (opening i.u i.N) (repair i.u i.N) i.b (out i) (bill i)
  positive : ∀ i, 0 ≤ bill i
  program : Paced F Call.read (fun i => display (out i)) bill
    (fun i => logFactor (H*i.N))

end NR53.Branched.Rescan.Outer
