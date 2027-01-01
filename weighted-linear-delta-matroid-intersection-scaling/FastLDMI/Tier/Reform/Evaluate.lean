import FastLDMI.Tier.Reform.Inputs

/-! # Costed normalization and post-exchange contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Reform
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier TimeSplit
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j H N M u a : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)} {i : Fin k}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {o : Adapt.Output K k m} {U : Sweep.Tables K k m}
  {S₀ T₀ B C ε : ℝ} {g : Kernels}

structure Archive (K : Type) (k m : ℕ) where
  plan : Adapt.Output K k m
  log : Sweep.Tables K k m
  matrix : Sq K m

structure Correct (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) (v : Archive K k m) : Prop where
  steps : Adapt.GoodAt true R (zones e F) (lengths F) (start e q D) v.plan
  first : Sweep.Correct (Sweep.fans v.plan.rho (zones e F)) v.plan.hub
    (zones e F) (-Y) v.log
  base : v.matrix = Y

def price (C ε : ℝ) (N m k H u a : ℕ) (mode : Adapt.Mode) :=
  128*(m+1)^2 + Adapt.cost C ε N k m H u mode + (Sweep.charge C ε m+64)*m^2*a

variable [DecidableEq K]

/-- Specialization of the adaptive algorithm that trims rows to both endpoint prices. -/
def control (g : Kernels) (hn : 0 < m) (mode : Adapt.Mode) (x : Redo.Inputs K k m) := do
  let b ← ref g.menu
  let f ← ref x.rows
  let z ← ref x.zones
  let l ← ref x.lengths
  let q ← ref x.prices
  invoke (Adapt.runWith true b hn f z l q mode)

def evaluate (g : Kernels) (pos : 0 < m) (mode : Adapt.Mode) (H : ℕ)
    (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) := do
  let p ← feed e F q D R Y
  let o ← control g pos mode p
  let t ← Redo.call g H p o
  ref (Archive.mk o t Y)

section
omit [Fintype V]

theorem plan_spec (s : Redo.Scale g ε S₀ T₀ B C m k N H M u a)
    (h : Geometry e F H) (v : Trial.Tests e F X D) (w : Trial.Answers e F X D R)
    (q : V → ℤ) (Y : Sq K m) (mode : Adapt.Mode) :
    let b := control g s.pos mode (inputs e F q D R Y)
    Adapt.GoodAt true R (zones e F) (lengths F) (start e q D) b.val ∧
      b.time ≤ 11+Adapt.cost C ε N k m H u mode := by
  have z : m ≤ N := by have := s.size; omega
  obtain ⟨b,j⟩ := Adapt.runWith_spec true s.bank.menu s.bank.positive.le s.pos (v.nonzero w)
    (nested h.ordered e) (support w) h.cap (h.size.trans z) z s.wide
    (lengths F) (start e q D) mode
  refine ⟨b,?_⟩
  simp only [control,inputs,bind_time,ref_val,ref_time,invoke_time]
  omega

omit [DecidableEq K] in
theorem log_spec (s : Redo.Scale g ε S₀ T₀ B C m k N H M u a)
    (h : Geometry e F H) (w : Trial.Answers e F X D R)
    (l : Adapt.GoodAt true R (zones e F) (lengths F) (start e q D) o) (Y : Sq K m) :
    let b := Redo.call g H (inputs e F q D R Y) o
    Sweep.Correct (Sweep.fans o.rho (zones e F)) o.hub (zones e F) (-Y) b.val ∧
      b.time ≤ 7+(Sweep.charge C ε m+64)*m^2*a := by
  obtain ⟨b,j⟩ := Adapt.motion_spec s.sweep l (nested h.ordered e) (support w) h.size
    (convex h.packed) h.cap (fun _ _ t => t) (-Y)
  refine ⟨b,?_⟩
  simp only [Redo.call,inputs,bind_time,ref_val,ref_time,invoke_time]
  omega

theorem evaluate_spec (s : Redo.Scale g ε S₀ T₀ B C m k N H M u a)
    (h : Geometry e F H) (v : Trial.Tests e F X D) (w : Trial.Answers e F X D R)
    (q : V → ℤ) (Y : Sq K m) (mode : Adapt.Mode) :
    (evaluate g s.pos mode H e F q D R Y).Ensures (Correct e F q D R Y)
      (price C ε N m k H u a mode) := by
  obtain ⟨p,i⟩ := plan_spec s h v w q Y mode
  obtain ⟨b,j⟩ := log_spec s h w p Y
  have t := feed_time e F q D R Y h.size
  simp only [Ensures,evaluate,bind_time,bind_val,ref_val,ref_time,feed_val]
  refine ⟨⟨p,b,rfl⟩,?_⟩
  unfold price
  linarith only [i,j,t,show 0 < (m+1)^2 by positivity]

end

end
end FastLDMI.Tier.Reform
