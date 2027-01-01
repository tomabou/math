import FastLDMI.Global.Cache.Blocks

/-! # Execution on a metered postorder traversal -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def tape (d : Axis V) (g : Kernels) (p : V → V) (X : Matrix V V K) (D : Finset V)
    (t : Stripe V K × List (Event V K)) := do
  let x ← Pulse.fst t
  let r ← Pulse.snd t
  let s ← vector r
  blocks d g s x p X D

theorem blocks_mono (h : k ≤ n) : blocksCost B C ε N n k u ≤ blocksCost B C ε N n n u := by
  unfold blocksCost Former.denseFee
  gcongr

private theorem tape_bound {t b : ℕ} (l : k ≤ n) (h : t ≤ b) :
    2+1+(2+1+(4+k*7+1+t)) ≤ 12*(n+1)^2 + b := by
  nlinarith only [l,h,Nat.zero_le n,Nat.zero_le (n^2)]

theorem tape_spec (r : Scale g ε S U B C d.len d.len N H M u a) (j : Switch P P D)
    (t : Stripe V K × List (Event V K)) (f : ∃ Z, Extracted P D t.1 Z t.2 (stripe A) L)
    (l : t.2.length ≤ d.len) :
    (tape d g P.mate P.mat D t).Ensures (fun Y => Y = Table.inBasis L (-P.mat))
      (12*(d.len+1)^2 + blocksCost B C ε N d.len d.len u) := by
  obtain ⟨Z,c⟩ := f
  obtain ⟨w,x,_,_,z⟩ := c.path
  have h := blocks_spec (r.reduce l) j w
  rw [x,z] at h
  unfold tape
  apply Ensures.mono (n:=2+1+(2+1+(4+t.2.length*7+1+blocksCost B C ε N d.len d.len u)))
  · apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (vector_val t.2) (vector_time t.2).le
    exact ⟨h.1,h.2.trans (blocks_mono l)⟩
  exact tape_bound l le_rfl

end
end FastLDMI.Global.Cache
