import FastLDMI.Small.Code.Side

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable {o : V → V → Pulse K}

def side (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K)
    (w : V → List V) (o : V → V → Pulse K) := slab v v C C (sideCell v m S w o)

theorem side_val (v : Axis V) (z : Surface P (inside C) b M)
    (a : agrees C b.m L o) (S : V → Answer V K) :
    agrees C b.m (L * cut C (rotate b.m S)) (cell (side v C b.m S (bank v C b.m) o).val) := by
  intro i g j d w
  rw [cell_val,side,slab_val,if_pos ⟨g,d⟩]
  exact sideCell_val v z a S i g j d w

theorem side_le (v : Axis V) (C : Finset V) (m : V → V)
    (S : V → Answer V K) (k : ∀ i j, (o i j).time ≤ 7) :
    (side v C m S (bank v C m) o).time ≤ 250*extent v C+30*crosses C m := by
  have t := sum_le_sum (s:=C) fun i _ => sum_le_sum (s:=C) fun j _ =>
    sideCell_le v C m S k i j
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at t
  apply le_trans (slab_le ..)
  refine (Nat.add_le_add_left t _).trans ?_
  unfold extent crosses
  nlinarith

def twice (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (w : V → List V) := do
  let A ← side v C x.m S w (cell x.B)
  side v C x.m S w (fun i j => cell A j i)

theorem flip_agrees (a : agrees C m L o) : agrees C m Lᵀ (fun i j => o j i) :=
  fun i p j g w => a j g i p w.symm

theorem twice_val (v : Axis V) (z : Surface P (inside C) x.toBed M)
    (S : V → Answer V K) :
    agrees C x.m (middle C x S) (fun i j => cell (twice v C x S (bank v C x.m)).val j i) := by
  have a := side_val v z (L:=x.B) (o:=cell x.B) (fun _ _ _ _ _ => rfl) S
  have b := flip_agrees (side_val v z (flip_agrees a) S)
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc] at b
  exact b

theorem twice_le (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K) :
    (twice v C x S (bank v C x.m)).time ≤ 501*extent v C + 60*crosses C x.m := by
  apply le_trans (block (side_le v C x.m S (o:=cell x.B) (fun _ _ => le_rfl))
    (fun A => side_le v C x.m S (o:=fun i j => cell A j i) (fun _ _ => le_rfl)))
  unfold extent; omega


end
end FastLDMI.Small.Code
