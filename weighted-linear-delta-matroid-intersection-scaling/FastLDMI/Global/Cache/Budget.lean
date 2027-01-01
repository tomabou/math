import FastLDMI.Global.Cache.Execute

/-! # Quadratic times fourth-root bound for a complete table rebuild -/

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

def rate (B C ε : ℝ) (N : ℕ) :=
  1525 + 2 * TimeSplit.factor B ε N + 3 * TimeSplit.fee C ε N

theorem account (h : Tier.Service.Size n N M u) :
    cost B C ε N n u ≤ rate B C ε N * N * u * N := by
  have b := h.large
  have p : 1 ≤ u := h.up
  have r : (n+1)^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) 2
  have t : n+n+1 ≤ N := by omega
  let x := TimeSplit.factor B ε N
  let y := TimeSplit.fee C ε N
  unfold cost runCost blocksCost Former.denseFee fee Odd.elimRate rate
  calc
    _ = 1525*1*(n+1)^2 + 2*x*u*(n+1)^2 + 3*y*N*((n+n+1)*u) := by
      dsimp only [x,y]; ring
    _ ≤ 1525*u*N^2 + 2*x*u*N^2 + 3*y*N*(N*u) := by gcongr
    _ = _ := by dsimp only [x,y]; ring

theorem sizeScale (h : Tier.Service.Size n N M u) (z : Realizes g ε S U B C) :
    Redo.Scale g ε S U B C n n N 0 M u 1 :=
  ⟨z,h.pos,by have := h.pos; have := h.large; omega,le_rfl,h.cover,h.fourth,
    Nat.one_pos,.inl (Nat.zero_le _)⟩

variable {v : Axis (Axes T I)} {y : Numeric.Face T I K} {X : Store (Axes T I) K}

theorem build (h : Tier.Service.Size v.len N M u) (z : Realizes g ε S U B C)
    (p : Alt y.chart.mat) (o : Tier.Panel.Ordinary y X) :
    ∃ G, Scaling.Task.Under (task v g) (X,y.chart.mat) G (rate B C ε N * N * M * N) ∧
      FullTable y X G := by
  obtain ⟨l,c⟩ := execute_ok (sizeScale h z) p o
  exact ⟨_,⟨_,⟨rfl,rfl⟩,c.trans ((account h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.limited)))⟩,l⟩

end
end FastLDMI.Global.Cache
