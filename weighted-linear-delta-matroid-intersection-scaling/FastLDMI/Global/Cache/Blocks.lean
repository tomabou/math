import FastLDMI.Global.Cache.Action

/-! # Indexing the postorder tape and recovering both factors -/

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

def blocks (d : Axis V) (g : Kernels) (s : Fin k → Event V K)
    (x : Stripe V K) (p : V → V) (X : Matrix V V K) (D : Finset V) := do
  let e ← OrderTape.index d s
  let b ← Ground.Code.prepare d p X D x
  let Z ← ref b.old
  let R ← product d e g s p Z
  action d e g R X

def blocksCost (B C ε : ℝ) (N n k u : ℕ) :=
  1148*(n+1)^2 + Former.denseFee B C ε N n k u + fee B C ε N n u

private theorem blocks_bound {t x p y c b : ℕ} (h : t ≤ 96*(n+1)^2)
    (v : x ≤ 620*(n+1)^2) (q : p ≤ 332*(n+1)^2 + b) (w : y ≤ 90*(n+1)^2 + c) :
    t+1+(x+1+(1+1+(p+1+y))) ≤ 1148*(n+1)^2+b+c := by
  linarith only [h,v,q,w,show 0 < (n+1)^2 by positivity]

theorem blocks_spec (r : Scale g ε S U B C d.len k N H M u a)
    (j : Switch P P D) (w : Unroll.Path P D s) :
    let y := blocks d g s (w.x 0) P.mate P.mat D
    y.val = Table.inBasis (w.L k) (-P.mat) ∧
    y.time ≤ blocksCost B C ε N d.len k u := by
  have ut := OrderTape.index_time d s r.rows
  have y := Ground.Code.prepare_time d P.mate P.mat D (w.x 0)
  have z : (Ground.Code.prepare d P.mate P.mat D (w.x 0)).val = base w P :=
    Ground.Code.prepare_val d (leaves w j)
  let e := (OrderTape.index d s).val
  obtain ⟨c,t⟩ := product_spec r j d e w
  obtain ⟨v,b⟩ := action_spec r d e (w.L k) P.mat ((w.valid k).unit j.old)
  have o : (base w P).old = w.L 0 := rfl
  dsimp only [e] at c t v b
  simp only [blocks,bind_time,bind_val,ref_time,ref_val,z,o,c,v]
  exact ⟨trivial,blocks_bound ut y t b⟩

end
end FastLDMI.Global.Cache
