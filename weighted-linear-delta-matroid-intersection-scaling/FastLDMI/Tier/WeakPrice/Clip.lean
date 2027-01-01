import FastLDMI.Tier.WeakPrice.Local

/-! # Discarding inactive columns in a regularity test -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}


theorem probe_link (X : Matrix V V K) (L : Polar.Change V K) (x : V → K) :
    Sectional.probe (slide X * L) x =
      X *ᵥ pos (L *ᵥ Sum.elim (0 : V → K) x) + Sectional.probe L x := by
  rw [Sectional.probe,←mulVec_mulVec,slide_mv]; rfl

theorem probe_eq (x : V → K) (u : c i) (L : Polar.Change V K) :
    Sectional.probe (slide (Sectional.keep c X) * part (lift c) L) x i =
      Sectional.probe (slide X * part (lift c) L) x i := by
  rw [probe_link,probe_link,Pi.add_apply,Pi.add_apply]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  by_cases t : c j
  · rw [keep_same u t]
  have h : pos (part (lift c) L *ᵥ Sum.elim (0 : V → K) x) j = 0 :=
    part_mv_out (i:=inl j) (C:=lift c) t _ _
  rw [h,mul_zero,mul_zero]

theorem probe_full (L : Polar.Change V K) (x : V → K)
    (h : ∀ i, c i → x i = 0) :
    Sectional.probe (slide X * part (lift c) L) x = x := by
  have e : part (lift c) L *ᵥ Sum.elim (0 : V → K) x = Sum.elim (0 : V → K) x := by
    ext i
    by_cases a : lift c i
    · have v : vector (lift c) (Sum.elim (0 : V → K) x) = 0 := by
        ext j; cases j <;> simp [vector]
        exact h _
      have u := congrFun ((part_split (lift c) L).mv (Sum.elim (0 : V → K) x)) i
      rw [v,mulVec_zero,vector_here a] at u
      rw [←u]
      have w := congrFun v i
      rw [vector_here a] at w
      exact w.symm
    exact part_mv_out a _ _
  rw [probe_link,Sectional.probe,e]
  change X *ᵥ (0:V → K) + x = x
  rw [mulVec_zero,zero_add]

theorem extend_probe (z : Stable (slide (Sectional.keep c X) * part (lift c) L)) :
    Stable (slide X * part (lift c) L) := by
  intro v h
  have y : vector c v = 0 := by
    apply z
    rw [probe_split ((split_slide (keep_split c X)).mul (part_split ..))]
    ext i
    by_cases u : c i
    · rw [vector_here u,probe_eq _ u,h]
    exact vector_away u _
  have a : ∀ i, c i → v i = 0 := by
    intro i u; rw [←vector_here u v,y]; rfl
  exact (probe_full (X:=X) L v a).symm.trans h

theorem extend_link
    (z : Shows (slide (Sectional.keep c X) * part (lift c) L * graph (within c J) 0) ∅) :
    Shows (slide X * part (lift c) L * graph (within c J) 0) ∅ := by
  rw [←trial_test,trial,turn_empty,Matrix.one_mul,Matrix.mul_assoc] at z ⊢
  rw [←part_turn,←part_within (lift c) L,←part_mul (part_split ..) (split_turn c _)] at z ⊢
  exact extend_probe z

end
end FastLDMI.Tier.WeakPrice
