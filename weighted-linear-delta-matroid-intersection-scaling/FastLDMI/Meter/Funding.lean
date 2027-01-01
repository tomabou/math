import FastLDMI.Meter.Account

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {n B : ℕ} {J : Finset V}

/-- Coordinates either staying at their old height, moving down, or ending in
    a component no larger than two thirds of the active set. -/
def Light (C : Finset V) (x y : Store V K) (i : V) :=
  joint y i i ≤ joint x i i ∨ 3*size C y i ≤ 2*C.card

theorem credit_light (a : C.card ≤ 2^B) (z : Shift C x y u) (t : 0 < u)
    (s : J ⊆ C) (r : ∀ i ∈ J, Light C x y i) :
    (n:ℤ)*J.card ≤ credit n B C x y u := by
  rw [credit_eq]
  have d (i : V) (p : i ∈ J) : u ≤ dropAt B C x y u i := by
    rcases r i p with e|e
    · exact dropAt_inactive t.le z (s p) e
    exact dropAt_small t.le z (s p) a e
  have e := sum_le_sum_of_subset_of_nonneg (f:=fun i => (n:ℤ)*dropAt B C x y u i +
    loss C x y u i) s fun i b _ => add_nonneg
      (mul_nonneg (Int.ofNat_nonneg _) (dropAt_nonneg t.le z b)) (loss_nonneg z b)
  refine le_trans ?_ e
  have h : (n:ℤ)*J.card = ∑ _i ∈ J, (n:ℤ) := by simp [mul_comm]
  rw [h]
  exact sum_le_sum fun i b => le_add_of_le_of_nonneg (by
    have m : (1:ℤ) ≤ dropAt B C x y u i := by have := d i b; omega
    simpa using mul_le_mul_of_nonneg_left m (Int.ofNat_nonneg n)) (loss_nonneg z (s b))

theorem energy_nonneg (n B : ℕ) (C : Finset V) (x : Store V K) :
    0 ≤ energy n B C x := by
  exact sum_nonneg fun i _ => add_nonneg
    (mul_nonneg (Int.ofNat_nonneg _) (add_nonneg (joint_nonneg ..)
      (sum_nonneg fun _ _ => rank_nonneg ..))) (sum_nonneg fun _ _ => joint_nonneg ..)

theorem heightRate_le (B : ℕ) (C : Finset V) : heightRate B C ≤ 1+2*((B:ℤ)+1) := by
  have e := (card_filter_le (s:=bands B) (p:=fun i => i ≤ C.card)).trans (bands_card B)
  unfold heightRate steps
  omega

theorem energy_le {H : ℤ} (n B : ℕ) (g : ∀ i ∈ C, joint x i i ≤ H) :
    energy n B C x ≤ rate n B C * H := by
  have p (i : V) (a : i ∈ C) : tall B C x i ≤ heightRate B C * H := by
    have w := sum_le_sum (s:=steps B C.card) (f:=fun k => rank C x i k)
      (g:=fun _ => H) (fun k _ => (rank_cap C x i k).trans (g i a))
    simp only [sum_const,nsmul_eq_mul] at w
    rw [heightRate,tall,add_mul,one_mul]
    exact add_le_add (g _ a) w
  have w (i : V) (a : i ∈ C) : volume C x i ≤ (C.card:ℤ)*H := by
    simpa only [sum_const,nsmul_eq_mul,volume] using sum_le_sum (s:=C) (f:=joint x i)
      (g:=fun _ => H) (fun j _ => (highest x i j).trans (g i a))
  refine (sum_le_sum (s:=C) (fun i a => add_le_add
    (mul_le_mul_of_nonneg_left (p i a) (Int.ofNat_nonneg n)) (w i a))).trans ?_
  simp only [sum_const,nsmul_eq_mul,rate]
  exact le_of_eq (by ring)


end
end FastLDMI.Meter
