import FastLDMI.Tier.Rewrite.Match

/-! # Equality of local caps after the physical selection -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}


structure Regular (S : Selection V K) (C : V → Prop) (P : Book V K) : Prop
    extends Fits S C P where
  closed : ∀ i, C i → C (P.mate i)
  ordinary : ∀ i, C i → P.mate i ≠ i
  together : S.Together C

namespace Regular
variable (g : Regular S C P) (s : Span C a)
include g s
omit [Fintype V]

theorem paired (w : P.paired a J₀) : P.paired a (J₀ ∆ pull a S.pick) := by
  intro i u
  obtain ⟨j,v⟩ := s.fill _ (g.closed _ (s.mem i))
  have n : i ≠ j := by
    rintro rfl
    exact g.ordinary _ (s.mem _) v.symm
  have h : a j = S.book.mate (a i) := v.trans (g.mate _ (s.mem i)).symm
  have f : (j ∈ J₀ ↔ i ∈ J₀) := by
    constructor
    · intro y
      obtain ⟨l,b,d,_⟩ := w _ y
      rw [← g.mate _ (s.mem j),h,g.invol _ (s.mem i)] at d
      exact s.inj d ▸ b
    intro y
    obtain ⟨l,b,d,_⟩ := w _ y
    exact s.inj (d.trans v.symm) ▸ b
  refine ⟨j,?_,v,n⟩
  simp only [mem_symmDiff,pull,mem_filter,mem_univ,true_and,f,h,← g.together _ (s.mem i)]
  simpa only [mem_symmDiff,pull,mem_filter,mem_univ,true_and] using u

theorem inputs (o : V → ℤ) (J : Finset U) :
    (S.updated o).paired a (J ∆ pull a S.pick) ↔ P.paired a J := by
  rw [paired_eq (P:=S.updated o) (P₀:=P) s g.mate]
  refine ⟨fun y => ?_,g.paired s⟩
  simpa only [Table.twice] using g.paired s y

theorem price (o : V → ℤ) :
    (S.updated o).pay ∘ a = LDMI.change (pull a S.pick) (P.pay ∘ a) := by
  ext i
  simp [Selection.updated,LDMI.change,flipPrice,pull,g.pay _ (s.mem i)]

theorem bill :
    (∑ i, S.bill (a i)) = cost (P.pay ∘ a) (pull a S.pick) := by
  simp only [cost,pull,sum_filter,Function.comp_apply]
  apply sum_congr rfl
  intro i _
  simp only [Selection.bill,Selection.amount,g.mate _ (s.mem i),
    if_neg (g.ordinary _ (s.mem i)),g.pay _ (s.mem i)]

theorem cap (u : Balanced S C P o q p) (J : Finset U) :
    ((S.updated o).tile a p N).cap (J ∆ pull a S.pick) = (P.tile a q M).cap J := by
  have y := u s
  simp only [tally,sum_add_distrib,←mul_sum,g.bill s] at y
  change 2 * (cost ((S.updated o).pay ∘ a) (J ∆ pull a S.pick) - ∑ i, o (a i)) -
      (∑ i, p (a i)) = 2 * (cost (P.pay ∘ a) J - ∑ i, P.offset (a i)) - ∑ i, q (a i)
  rw [g.price s,cost,sum_change,show pull a S.pick ∆ (J ∆ pull a S.pick) = J by
    ext; simp only [mem_symmDiff]; tauto]
  unfold cost at y ⊢
  omega

theorem relation {H : Polar.Change U K}
    (u : Balanced S C P o q p)
    (v : block a N = H * block a M * turn K (pull a S.pick)) :
    Table.Relation ((S.updated o).tile a p N) (P.tile a q M) (pull a S.pick) H := by
  refine ⟨g.inputs s _,fun J _ => g.cap s u J,?_⟩
  change H * block a M = block a N * turn K (pull a S.pick)
  rw [v,Matrix.mul_assoc,turn_twice,Matrix.mul_one]

end Regular

end
end FastLDMI.Tier.Rewrite
