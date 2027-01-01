import FastLDMI.Tier.Weak.Perform
import FastLDMI.Tier.Tiny.Combine

/-! # Cost bounds on a union of roots by local coordinate slicing -/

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


theorem stable_chart (L : Polar.Change V K) :
    Stable L ↔ IsUnit (L.submatrix inr inr).det := by
  have eq (x : V → K) : Sectional.probe L x = L.submatrix inr inr *ᵥ x := by
    ext i
    change ∑ j, L (inr i) j * Sum.elim (0 : V → K) x j = _
    rw [Fintype.sum_sum_type]
    simp only [elim_inl,elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,zero_add]
    rfl
  simp only [Stable,eq,unit_iff]

theorem stable_block (s : Span c e) (a : Split (lift c) (lift c) L)
    (b : Stable L) : Stable (block e L) := by
  rw [stable_chart] at *
  exact restrict_unit (X:=L.submatrix inr inr) s (fun i j n => @a (inr i) (inr j) n) b

theorem shows_block (s : Span c e) (a : Split (lift c) (lift c) L)
    (b : Shows (L * graph J 0) D) : Shows (block e L * graph (pull e J) 0) (pull e D) := by
  rw [← trial_test] at b ⊢
  have y := stable_block s (trial_split a J D) b
  rw [trial,block_mul s (split_turn c D),block_mul s a,sub_turn s,sub_turn s] at y
  exact y

theorem within_block (s : Span c e) (a : Shows (part (lift c) L * graph (within c J) 0) D) :
    Shows (block e L * graph (pull e J) 0) (pull e D) := by
  have y := shows_block s (part_split ..) a
  have h : pull e (within c J) = pull e J := by
    ext i; simp only [mem_pull,mem_within,and_iff_left (s.mem i)]
  rwa [h,block_part s] at y

theorem cost_block (s : Span c e) (q : V → ℤ) (J : Finset V) :
    cost (q ∘ e) (pull e J) = cost q (within c J) := by
  exact sum_bij (fun i _ => e i)
    (fun _ a => (mem_within ..).mpr ⟨(mem_pull ..).mp a,s.mem _⟩)
    (fun _ _ _ _ h => s.inj h) (fun i h => by
      obtain ⟨j,u⟩ := s.fill _ (within_scope _ _ i h)
      exact ⟨j,(mem_pull ..).mpr (u.symm ▸ within_subset _ _ h),u⟩) (fun _ _ => rfl)

theorem card_block (s : Span c e) (J : Finset V) :
    (pull e J).card = (within c J).card := by
  have h := cost_block s (fun _ => (1:ℤ)) J
  simp [cost] at h
  exact h

end
end FastLDMI.Tier.WeakPrice
