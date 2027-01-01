import FastLDMI.Armed.History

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
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem dist_ceiling (w : Scope n B P Q C D h q L τ)
    (s : Solved n P Q C h q L τ z M) (k : i ∈ C) (v : j ∈ C) :
    dist P.mate (tree h q τ) z.out 0 i j ≤ B := by
  classical
  rw [dist]
  split
  · exact Int.natCast_nonneg _
  rename_i y
  have u := Span.subtype (inside C)
  have m : Repaired (Subtype.val : Subtype (inside C) → V) (inside C) P Q
      (tree h q τ) z.out L M := ⟨w.forest,s.forest,s.above u⟩
  have e := m.depth w.raise u k v (fun d => y (.inl d)) (fun d => y (.inr d))
  rw [increase_eq P Q u] at e
  rw [zero_add]
  exact (le_abs_self _).trans (e.trans w.limit)

theorem gap_ceiling (w : Scope n B P Q C D h q L τ)
    (s : Solved n P Q C h q L τ z M) (k : J ⊆ C) :
    gap P.mate J (tree h q τ) z.out 0 ≤ (J.card : ℤ)^2 * B := by
  refine le_trans (sum_le_sum (s:=J) (fun i a => sum_le_sum (s:=J)
    (fun j b => dist_ceiling w s (k a) (k b)))) ?_
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [DecidableEq K]

theorem both (w : Scope n B P Q C D h q L τ)
    (g : Marked P D (inside C) h q L τ) (s : Solved n P Q C h q L τ z M)
    (a : History n B P Q D C h q L τ z M) (t : ℕ) (j : (C ∩ D).Nonempty) :
    bill (touched t D) C h τ z ≤
      40 * (C.card : ℤ) * (C ∩ D).card + 5 * t * (↑(C ∩ D).card : ℤ)^2 * B := by
  have m := proper_history w g s a t
  have v := integral w g s a t j
  have p := gap_ceiling w s (D:=D) (J:=C ∩ D) inter_subset_left
  have x := mul_le_mul_of_nonneg_left p (Int.natCast_nonneg t)
  rw [bill_decompose j]
  have g₀ : (1:ℤ) ≤ (C ∩ D).card := by exact_mod_cast card_pos.mpr j
  have z₀ := le_mul_of_one_le_right (Int.natCast_nonneg (C ∩ D).card) g₀
  have d := mul_le_mul_of_nonneg_left z₀
    (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg B))
  rw [credit_live j] at m
  unfold price at m v
  linarith [Int.natCast_nonneg C.card,mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg B)]


end
end FastLDMI.Armed
