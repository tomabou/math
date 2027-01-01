import FastLDMI.Execution.Boundary.Panel

/-! # One paid probe and the branch that executes the requested search -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def probe (x : Archive m i K) : Script p Bool := do
  let l ← slot x.active
  let f ← slot x.snap
  let u ← slot f.tree
  invoke (.probe l u)

def marked (a : I → ℤ) (x : Archive m i K) : Script p (Archive m i K) := do
  let y ← panel p .depthZero a x
  invoke (.price a x y)

def consume (a : I → ℤ) (b : Bool) (x : Archive m i K) : Script p (Archive m i K) :=
  choose b
    (fun _ => do
      let yes ← probe p x
      choose yes (fun _ => marked p a x) (fun _ => slot x))
    (fun _ => do
      let yes ← probe p x
      choose yes (fun _ => panel p .single a x) (fun _ => slot x))

theorem probe_eq (x : Archive m i K) : Same (probe p x) (p.cfg.ask x) := by
  unfold probe Solver.ask
  iterate 3
    refine Same.seq (Same.slot _) fun _ => ?_
  exact Same.invoke (.probe _ _)

theorem marked_eq (a : I → ℤ) (x : Archive m i K) :
    Same (marked p a x) (Tail.take p.cfg p.pricer a x) := by
  unfold marked Tail.take
  apply Same.seq
  · exact panel_eq p .depthZero a x
  intro y
  exact Same.invoke (.price a x y)

theorem consume_eq (a : I → ℤ) (b : Bool) (x : Archive m i K) :
    Same (consume p a b x) (Lower.consume p.cfg p.pricer a b x) := by
  unfold consume Lower.consume Tail.consume Solver.single
  apply Same.branch
  · apply Same.seq
    · exact probe_eq p x
    intro
    apply Same.branch
    · exact marked_eq p a x
    · exact Same.slot _
  · apply Same.seq
    · exact probe_eq p x
    intro
    apply Same.branch
    · exact panel_eq p .single a x
    · exact Same.slot _

end
end FastLDMI.Boundary
