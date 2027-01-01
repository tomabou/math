import FastLDMI.Global.Cache.Apply

/-! # Congruence from two metered matrix products -/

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
theorem square_spec (r : Scale g ε S U B C n k N H M u a)
    (Z A : Sq K n) (s : IsUnit Z.det) :
    let y := applyBasis g Z A
    y.val = Table.inBasis Z (-A) ∧ y.time ≤ fee B C ε N n u := by
  have b := r.bank
  have l := r.size
  have e := inverse s (generalized_profile b.schur.good Z)
  have t := (generalized_le b.schur.good Z).trans (Odd.eliminate_cost b.schur b.positive.le
    K (by omega : n+1 ≤ N) r.wide)
  have h := TimeSplit.wide b.menu b.positive.le K (by omega : 0 < N) (by omega : n ≤ N)
    (by omega : n ≤ N) (by omega : n ≤ N) r.wide
  have f := flip_time (slots n) (slots n) Z⁻¹
  rw [slots_len] at f
  have m := negate_time A
  obtain ⟨v₁,h₁⟩ := mul_eq b.menu.good (Z⁻¹)ᵀ (-A)
  obtain ⟨v₂,h₂⟩ := mul_eq b.menu.good ((Z⁻¹)ᵀ * (-A)) Z⁻¹
  simp only [applyBasis,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,negate_val,e,
    Pulse.flip_val,v₁,h₁,v₂,h₂]
  unfold fee
  exact ⟨rfl,square_bound m f t h⟩

end
end FastLDMI.Global.Cache
