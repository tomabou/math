import FastLDMI.Redo.Emit

/-! # Scheduling the two online row and first-contact evaluators -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {e : V ≃ Fin n} {R : Matrix (Fin k) V K}
  {o : Adapt.Output K k n} {T : Sweep.Tables K k n} {A : Store V K}
  {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

structure Scale (g : Kernels) (ε S U B C : ℝ) (n k N H M u a : ℕ) : Prop where
  bank : Realizes g ε S U B C
  pos : 0 < n
  size : n+2 ≤ N
  rows : k ≤ n
  thin : N ≤ M^2
  wide : N ≤ u^4
  ordinary : 0 < a
  depth : H ≤ a^4 ∨ n ≤ a^4

def control (g : Kernels) (hn : 0 < n) (mode : Adapt.Mode) (x : Inputs K k n) := do
  let b ← ref g.menu
  let f ← ref x.rows
  let z ← ref x.zones
  let l ← ref x.lengths
  let q ← ref x.prices
  invoke (Adapt.run b hn f z l q mode)

def call (g : Kernels) (H : ℕ) (x : Inputs K k n) (o : Adapt.Output K k n) := do
  let b ← ref g.menu
  let z ← ref x.zones
  let A ← ref x.matrix
  invoke (Adapt.motion b H o z z A)

namespace Scale
variable (r : Scale g ε S U B C n k N H M u a)
include r

theorem sweep : Sweep.Regime g.menu ε C H n a M :=
  ⟨r.bank.menu,r.bank.positive.le,r.pos,r.ordinary,r.depth,Or.inl ((by
    have := r.size; omega : n ≤ N).trans r.thin)⟩

theorem normalize (d : Switch P Q D) (z : Answers w R) (h : (limits e s).Bounded H)
    (mode : Adapt.Mode) :
    let t := control g r.pos mode (inputs w Q e R)
    Plan Q w e R t.val ∧ t.time ≤ 11+Adapt.cost C ε N k n H u mode := by
  have c : n ≤ N := by have := r.size; omega
  obtain ⟨v,b⟩ := Adapt.run_spec r.bank.menu r.bank.positive.le r.pos (z.nonzero d e)
    (ordered w e) (z.support d e) h (r.rows.trans c) c r.wide (lengths s) (initial w e) mode
  refine ⟨⟨d,z,v⟩,?_⟩
  simp only [control,inputs,bind_time,ref_time,ref_val,invoke_time]
  omega

omit [DecidableEq K] in
theorem motion (p : Plan Q w e R o) (l : (limits e s).Convex) (h : (limits e s).Bounded H) :
    let t := call g H (inputs w Q e R) o
    Tables Q w e o (limits e s) t.val ∧
      t.time ≤ 7+(Sweep.charge C ε n+64)*n^2*a := by
  obtain ⟨v,b⟩ := Adapt.motion_spec r.sweep p.done (ordered w e)
    (p.answers.support p.swap e) r.rows l h (fun _ _ c => c) (origin w Q e)
  refine ⟨v,?_⟩
  simp only [call,inputs,bind_time,ref_time,ref_val,invoke_time]
  omega

end Scale

end
end FastLDMI.Redo
