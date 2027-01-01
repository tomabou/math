import FastLDMI.Meter.Delta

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

variable {k n B : ℕ} {D : Finset V}

theorem tall_scope (s : C ⊆ D) (r : i ∈ C)
    (w : ∀ j ∈ C, joint x i j = joint y i j)
    (v : ∀ j ∈ D, j ∉ C → joint y i j = 0) :
    tall B C x i = tall B D y i := by
  rw [rank_top,rank_top,w i r]
  exact congrArg (_+·) (sum_congr rfl fun _ a => rank_scope (band_pos a) s w v)

theorem tall_lift (t : 0 < u) (w : Lift C x y u) (r : i ∈ C) :
    tall B C y i = tall B C x i + heightRate B C * u := by
  have a : dropAt B C x y u i = 0 := by
    rw [dropAt_eq,w i r i r,sub_self,zero_add]
    exact sum_eq_zero fun k a =>
      sub_eq_zero.mpr (rank_lift (band_pos (mem_filter.mp a).1) (mem_filter.mp a).2 t w r).symm
  exact (sub_eq_zero.mp a).symm

theorem local_deficit (s : 0 ≤ u) (z : Shift C x y u) (r : i ∈ C) :
    ∀ k ∈ steps B C.card, 0 ≤ rank C x i k + u - rank C y i k :=
  fun _ t => sub_nonneg.mpr (rank_shift (band_pos (mem_filter.mp t).1) s z r)

theorem dropAt_base (s : 0 ≤ u) (z : Shift C x y u) (r : i ∈ C) :
    joint x i i + u - joint y i i ≤ dropAt B C x y u i := by
  rw [dropAt_eq]
  exact le_add_of_nonneg_right (sum_nonneg (local_deficit s z r))

theorem dropAt_nonneg (s : 0 ≤ u) (z : Shift C x y u) (r : i ∈ C) :
    0 ≤ dropAt B C x y u i :=
  (sub_nonneg.mpr (z i r i r)).trans (dropAt_base s z r)

theorem dropAt_small (s : 0 ≤ u) (z : Shift C x y u) (r : i ∈ C) (a : C.card ≤ 2^B)
    (g : 3*size C y i ≤ 2*C.card) :
    u ≤ dropAt B C x y u i := by
  rw [dropAt_eq]
  refine le_add_of_nonneg_of_le (sub_nonneg.mpr (z i r i r)) ?_
  obtain ⟨k,b,c,f⟩ := band_near (card_pos.mpr ⟨_,r⟩) a
  have v : k ∈ steps B C.card := mem_filter.mpr ⟨b,c⟩
  refine le_trans ?_ (single_le_sum (local_deficit s z r) v)
  rw [rank_zero (show size C y i < k by omega)]
  have := rank_nonneg C x i k
  omega

theorem dropAt_inactive (s : 0 ≤ u) (z : Shift C x y u) (r : i ∈ C)
    (g : joint y i i ≤ joint x i i) : u ≤ dropAt B C x y u i :=
  le_trans (by omega) (dropAt_base s z r)


end
end FastLDMI.Meter
