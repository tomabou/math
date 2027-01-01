import FastLDMI.Armed.Integral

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

variable [DecidableEq K]

theorem proper_history (w : Scope n B P Q C D h q L τ)
    (g : Marked P D (inside C) h q L τ) (s : Solved n P Q C h q L τ z M)
    (a : History n B P Q D C h q L τ z M) (t : ℕ) :
    bill (proper t (C ∩ D) D) C h τ z ≤
      price B t C * credit (C ∩ D) + (t:ℤ)*gap P.mate (C ∩ D) (tree h q τ) z.out 0 := by
  induction a with
  | @idle C h q L τ v =>
    have r : ∀ E ⊆ C, ¬ (E ∩ D).Nonempty := by
      rintro E k ⟨i,l⟩
      exact v i (k (mem_inter.mp l).1) (mem_inter.mp l).2
    rw [bill_zero (fun E a h f => by simp [proper,r E a])]
    simp only [rest,gap_zero,mul_zero,add_zero]
    exact mul_nonneg (price_pos ..) (credit_nonneg _)
  | @leaf C h q L R J e =>
    have d : gap P.mate (C ∩ D) (tree h q (.pair R J))
        (tree h (raised q P.pay Q.pay) (.pair R J)) 0 = 0 := by
      simp [gap,dist,joint,tree]
    simp only [bill,rest,tree_total _ w.root,tally,d,mul_zero,add_zero]
    exact mul_nonneg (price_pos ..) (credit_nonneg _)
  | @fork C h q L M l f x F Z o N hit old fam kids walk count ih =>
    have r : (C ∩ D).Nonempty := by
      obtain ⟨i,u,v⟩ := hit; exact ⟨i,mem_inter.mpr ⟨u,v⟩⟩
    apply add_walk fam r old walk t _ (rule_proper t C D K)
    apply collect fam r t B
    intro i b
    have d := w.kid old (kid_real w.valid old) b
    have v := kid_marked g old b
    exact bill_lift (inter_subset_inter (smaller ..) (Subset.refl _)) inter_subset_right
      (integral d v (fam.known i b) (kids i b) t)
      (ih i b d v (fam.known i b))


end
end FastLDMI.Armed
