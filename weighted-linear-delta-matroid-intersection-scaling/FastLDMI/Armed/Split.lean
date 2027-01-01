import FastLDMI.Armed.Gap

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability

theorem splits (z : Sane C m) (k : J ⊆ C) (t : ℕ) (b : V → V → ℤ)
    (p : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ b i j)
    (s : ∀ i ∈ J, ∀ j ∈ J, m i ≠ m j → 1 ≤ b i j) :
    ∑ h ∈ sons C m, extra J t (part C m h) ≤ (t : ℤ) * ∑ i ∈ J, ∑ j ∈ J, b i j := by
  rw [← sum_fiberwise_of_maps_to (s:=J) (t:=sons C m) (g:=m) (fun _ r => z.root _ (k r)),
    mul_sum]
  apply sum_le_sum
  intro h _
  have q (i : V) (r : i ∈ J.filter (fun i => m i = h)) :
      0 ≤ ∑ j ∈ J, b i j := sum_nonneg (p i (mem_filter.mp r).1)
  unfold extra
  split
  case isFalse => exact mul_nonneg (Int.ofNat_nonneg _) (sum_nonneg q)
  rename_i w
  obtain ⟨⟨i,r⟩,d⟩ := w
  obtain ⟨r,c⟩ := mem_inter.mp r
  obtain ⟨j,l,y⟩ := not_subset.mp d
  have a := (mem_part.mp r).2
  have u := s i c j l (fun g => y (mem_part.mpr ⟨k l,g.symm.trans a⟩))
  have v := le_trans u (single_le_sum (p i c) l)
  have w := v.trans (single_le_sum q (mem_filter.mpr ⟨c,a⟩))
  exact le_mul_of_one_le_right (Int.ofNat_nonneg _) w

theorem charge [DecidableEq K] (r : Rule C J t G) (k : J ⊆ C)
    (z : Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d) :
    total G C (Grove.clean C P.mate x d 1) ≤ total G C x +
      (t : ℤ) * gap P.mate J x (Grove.clean C P.mate x d 1) 1 := by
  apply (layer_step r z a).trans
  apply add_le_add_right
  exact splits (sane z a) k t _ (fun _ _ _ _ =>
    dist_pos (Meter.shift_clean z a) _ (mem_univ _) (mem_univ _))
    (fun _ wi _ _ => separated z a (k wi))


end
end FastLDMI.Armed
