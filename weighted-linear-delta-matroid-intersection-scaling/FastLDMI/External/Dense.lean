import FastLDMI.External.Gather

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def dense (G : MM.Kernels) (v : Axis V) (w : Axis W) (C : Finset V) (a : ℕ)
    (M : Matrix V V K) (E : Matrix W V K) := do
  let L ← gather v w C E M
  let x ← zeros w v K
  accumulate G.wide v w C a L x

theorem dense_ok (u : Rate v w G K C D n β) (q : C.card ≤ D.card^4)
    (c : ℕ) (M : Matrix V V K) (E : Matrix W V K) :
    (dense G v w C C.card M E).Ensures (Acts C E M) (6600 * unit c β n C D) := by
  have k := u.fuel.dense _ u.size.positive u.size.budget _ q
  constructor
  · apply acts
    intro i j g
    rw [dense,bind_val,bind_val,zeros_val,accumulate_val k _ _ _ _ _ g,gather_effect]
    simp
  simp only [dense,bind_time,zeros_val]
  have l := dense_le u.fuel u.size q (gather_count v w C E M).le 0
  have r : 6100*β*n*C.card*D.card ≤ 6100 * unit c β n C D := by
    apply le_trans _ (Nat.mul_le_mul_left 6100 (u.scale c))
    exact le_of_eq (by ring)
  have := l.trans r
  have := gather_le u c E M
  have := zeros_le w v K
  have := u.size.ground
  have := u.size.rows
  have := u.wide c
  have := u.pos c
  omega

theorem data (u : Rate v w G K C D n β) (c : ℕ)
    (h : ∀ i j, j ∈ C → (o i j).val = E i j ∧ (o i j).time ≤ 200) :
    (slab w v univ C o).Ensures (fun F => Same C F E) (1500*unit c β n C D) := by
  constructor
  · intro i j p
    rw [slab_val,if_pos ⟨mem_univ _,p⟩]
    exact (h i j p).1
  apply le_trans _ (Nat.mul_le_mul_left 1500 (u.data c))
  rw [← mul_assoc]
  apply slab_budget _ _ _ _ _ _ u.size.positive u.size.nontrivial
  · exact fun i _ j g => (h i j g).2
  · have := u.size.ground; have := u.size.rows;omega
  rw [card_univ,← w.length_eq]; exact Nat.mul_le_mul_right _ u.size.rows

theorem input (a : Same C F E) (b : Acts C F L H) : Acts C E L H := by
  intro U _ _ e d
  rw [b d,a.sub d]


end
end FastLDMI.External
