import FastLDMI.Tier.WeakPrice.Turn

/-! # Activation on any family of clipped roots and exactly two seats -/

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


def meet (c d : V → Prop) : V → Prop := fun i => c i ∧ d i

theorem within_meet (c d : V → Prop) (J : Finset V) :
    within d (within c J) = within (meet c d) J := by
  ext i; simp only [mem_within,meet,and_assoc]

theorem part_meet (c d : V → Prop) (L : Polar.Change V K) :
    part (lift d) (part (lift c) L) = part (lift (meet c d)) L := by
  classical
  ext i j
  simp only [part,of_apply,lift_eq,meet]
  split_ifs <;> tauto

theorem grouped_part (v : Grouped g L) (c : V → Prop) :
    Grouped g (part (lift c) L) := by
  intro i j n
  by_cases h : i = j
  · subst j; rfl
  by_cases u : lift c i
  · rw [part_here u ((part_split _ _ n).mp u)] at n
    exact v n
  exact (n (by rw [part_out u,one_apply,if_neg h])).elim

structure PairAt (σ : V → V) (i j : V) : Prop where
  first : σ i = i
  second : σ j = j
  diff : i ≠ j

theorem PairAt.only (v : PairAt P.mate i j) : Singles P.toInput {i,j} := by
  intro k t
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl | rfl
  · exact v.first
  exact v.second

theorem double_cost (q : V → ℤ) (b : i ≠ j) : cost q {i,j} = q i + q j := by
  rw [cost,sum_insert (by simpa using b),sum_singleton]

theorem together (a : i ≠ j) (e : c i ↔ c j) :
    (within c {i,j}).card % 2 = 0 := by
  by_cases h : c i
  · rw [within_inside _ _ (by simp [h,e.mp h]),card_insert_of_notMem (by simpa using a),
        card_singleton]
  rw [within_away _ _ (by simp [h,mt e.mpr h]),card_empty]

theorem start (v : Cache P Y All x L) (a : Closed x.m c)
    (j₀ : P.paired id J) (k₀ : PairAt P.mate i j)
    (m : Merges x.m g) (h : g i = g j) (u : c i) (t : c j)
    (p : V → ℤ) :
    Live g (part (lift c) L) (within c (J ∆ {i,j})) (setPrice P.mate x.q p)
      (fee c P J + p i + p j) := by
  refine ⟨local_iso v a,(grouped_part (sheet_group v) c).coarser m,?_,?_⟩
  · intro d b D o
    rw [part_meet,within_meet] at o
    have z : Closed x.m (meet c d) := fun _ _ w => and_congr (a w) (b (m w))
    rw [test_parity v z k₀.only j₀ o]
    exact together k₀.diff (and_congr ⟨fun _ => t,fun _ => u⟩ (b h))
  have y := test_budget v a k₀.only j₀ (setPrice P.mate x.q p) (fun _ n => if_neg n)
  rw [within_inside _ {i,j} (by simp [u,t]),double_cost _ k₀.diff,
    show setPrice P.mate x.q p i = p i from if_pos k₀.first,
    show setPrice P.mate x.q p j = p j from if_pos k₀.second,←add_assoc] at y
  exact y

end
end FastLDMI.Tier.WeakPrice
