import FastLDMI.External.Finish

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

theorem slab_budget {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    (v : Axis T) (w : Axis U) (R : Finset T) (J : Finset U) {o : T → U → Pulse K}
    (a : v.len+w.len ≤ 4*n) (b : R.card*J.card ≤ 3*n*k) (p : 0 < k) (q : 0 < n)
    (y : ∀ i ∈ R, ∀ j ∈ J, (o i j).time ≤ 200) :
    (slab v w R J o).time ≤ 1500*n*k := by
  apply le_trans (slab_le ..)
  have h := sum_le_sum (s:=R) fun i t => sum_le_sum (s:=J) fun j d => y i t j d
  simp only [sum_const,smul_eq_mul,← Nat.mul_assoc] at h
  nlinarith [Nat.le_mul_of_pos_right n p]

def display (v : Axis V) (w : Axis W) (C : Finset V) (A : Matrix V W K) :=
  slab w v univ C (fun i j => cell A j i)

theorem display_val (v : Axis V) (w : Axis W) (C : Finset V) (A : Matrix V W K) :
    Same C (display v w C A).val Aᵀ := by
  intro i j y
  simp [display,slab_val,y]

theorem display_le (u : Size v w C D n) (A : Matrix V W K) :
    (display v w C A).time ≤ 1500*n*C.card := by
  apply slab_budget _ _ _ _ _ _ u.positive u.nontrivial (by intros; simp)
  · have := u.ground; have := u.rows;omega
  rw [card_univ,← w.length_eq]
  exact Nat.mul_le_mul_right _ u.rows

def turn (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K) :=
  slab v w C univ (fun i j => cell E j i)

theorem turn_val (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K) :
    Same C (turn v w C E).valᵀ E := by
  intro i j y
  simp [turn,slab_val,y]

theorem turn_le (u : Size v w C D n) (E : Matrix W V K) :
    (turn v w C E).time ≤ 1500*n*C.card := by
  apply slab_budget _ _ _ _ _ _ u.positive u.nontrivial (by intros; simp)
  · have := u.ground; have := u.rows;omega
  rw [card_univ,← w.length_eq,mul_comm]
  exact Nat.mul_le_mul_right _ u.rows


end
end FastLDMI.External
