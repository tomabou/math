import FastLDMI.Armed.Break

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

def credit (E : Finset V) : ℤ := 2 * ((E.card - 1 : ℕ) : ℤ)

theorem credit_live (r : J.Nonempty) : credit J = 2 * J.card - 2 := by
  have := card_pos.mpr r
  unfold credit; omega

theorem credit_nonneg (E : Finset V) : 0 ≤ credit E := by unfold credit; omega

def debit (J E : Finset V) := 2 * (E.card : ℤ) - credit E - extra J 1 E

theorem debit_pos (J E : Finset V) : 0 ≤ debit J E := by
  unfold debit
  by_cases w : E.Nonempty
  · rw [credit_live w]; unfold extra; split <;> omega
  have a : ¬ someOnly J E := fun r => w (r.1.mono inter_subset_left)
  rw [extra,if_neg a]
  unfold credit; omega

theorem debit_one (J : Finset V) (s : C.Nonempty) : 1 ≤ debit J C := by
  rw [debit,credit_live s]; unfold extra; split <;> omega

theorem debit_sum (z : Sane C m) (r : (C ∩ D).Nonempty) :
    2 ≤ ∑ h ∈ sons C m, debit (C ∩ D) (part C m h ∩ D) := by
  obtain ⟨i,s⟩ := r
  obtain ⟨a,b⟩ := mem_inter.mp s
  have u := z.root _ a
  have v : (part C m (m i) ∩ D).Nonempty :=
    ⟨i,mem_inter.mpr ⟨mem_part.mpr ⟨a,rfl⟩,b⟩⟩
  by_cases t : C ∩ D ⊆ part C m (m i)
  · have w : C ∩ D ⊆ part C m (m i) ∩ D :=
      fun _ g => mem_inter.mpr ⟨t g,(mem_inter.mp g).2⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => debit_pos _ _) u)
    rw [debit,extra_zero _ w,credit_live v]; omega
  obtain ⟨j,d,g⟩ := not_subset.mp t
  obtain ⟨e,f⟩ := mem_inter.mp d
  have k : m i ≠ m j := fun c => g (mem_part.mpr ⟨e,c.symm⟩)
  have y : (part C m (m j) ∩ D).Nonempty :=
    ⟨j,mem_inter.mpr ⟨mem_part.mpr ⟨e,rfl⟩,f⟩⟩
  have sub : ({m i,m j} : Finset V) ⊆ sons C m := insert_subset u (singleton_subset_iff.mpr (z.root _ e))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => debit_pos _ _))
  rw [sum_pair k]
  exact (by decide : (2:ℤ) ≤ 1 + 1).trans (add_le_add (debit_one _ v) (debit_one _ y))


end
end FastLDMI.Armed
