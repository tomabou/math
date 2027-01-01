import FastLDMI.Arms.TJ.Gather.Found

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Gather

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

/-- The left segment is the fixed zero array. The right segment is the
computed vector. Charge a segment lookup at every scalar term node. -/
def query (N : List (Block V K)) (W : List (Label (Idx A (Fin n)) K))
    (r : V → K) : Measured (List K) :=
  let x := fill n (Loom.flat N) r
  let y := evaluate (wide A x.result) W
  ⟨y.result,x.time+y.time+Dag.Work W*steps [.read,.jump,.read]+
    steps [
      .read,.read,.jump,.read,.read,.jump,.write,.write]⟩

theorem query_run (w : Queue.Table h B s l C v z L J T π H W F)
    (u : Links h B s D m c v z 0 N L) (a : blank (erased D m s) r) :
    (query N W r).result = List.ofFn (fun i => r ⬝ᵥ F.arm i) := by
  simp only [query,u.fill_row w.plan.scheme.slice.march a,
    (evaluate_spec (wide A (TF.row v r)) W).1]
  apply List.ext_get
  · simp
  intro i h₁ h₂
  have n : i < W.length := by simpa using h₁
  simpa using (w.dot r ⟨i,n⟩).symm

theorem cost_query {x y t : ℕ} (u : x ≤ (c+50)*n+15) (v : y ≤ 11*t+3)
    (w : t ≤ 28*n) : x+y+t*3+8 ≤ (c+500)*(n+1) := by
  ring_nf at u ⊢
  omega

theorem runs (w : Queue.Table h B s l C v z L J T π H W F)
    (u : Links h B s D m c v z 0 N L) (d : Axis V) :
    Coat.Runs (erased D m s) (query N W) F (c+500) := by
  refine ⟨fun _ => query_run w u,?_⟩
  intro r
  have t := w.report.effort
  rw [Fintype.card_fin] at t
  exact (cost_query (u.fill_bound r)
    (evaluate_spec (wide A (fill n (Loom.flat N) r).result) W).2 t).trans
    (by rw [dim w d])

end Gather

end
end FastLDMI.Arms.TJ
