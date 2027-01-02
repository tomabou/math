import NR15.Tier.Threshold
import NR53.Rank
import NR53.FastElimination
import NR53.Slots

/-!
NR53's P.2 elimination returns the *rightmost* column rank profile.
This stronger invariant makes its paid code suitable for extracting all
tiers at once.  Columns in the input are ordered by increasing value.
-/
set_option autoImplicit false
namespace NR15.Tier.Profile
open NR53 NR53.Elim Finset
variable {F : Type} [Field F] {n w t : ℕ} {X : Grid F} {A B : Table F}

def Last (n w : ℕ) (A : Table F) : Prop :=
  ∀ i < n, ∀ j < w, A.1 i < j → A.2 i j = 0

theorem rightmost [DecidableEq F] (w : ℕ) (a : Mem F) :
    ∀ j < w, find w a < j → a j = 0 := by
  let p := scan w (fun j k => if a j = 0 then k else j)
  have aux (k : ℕ) (h : k ≤ w) (j : ℕ) (hj : j < k) (lt : p k < j) : a j = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (if a k = 0 then p k else k) < j at lt
      split at lt
      · by_cases e : j = k
        · subst j; assumption
        · exact ih (by omega) (by omega) lt
      · omega
  exact aux w le_rfl

theorem Last.reduce (a : Last n w A) (b : Last n w B) (hw : w ≤ t)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < w) (lt : A.1 i < j) :
    NR53.Elim.reduce n w t A.2 B i j = 0 := by
  rw [NR53.Elim.reduce, rectangle_in _ hi (hj.trans_le hw), a i hi j hj lt, dot]
  have term (k : Fin n) :
      coeff n w A.2 B i k.val * B.2 k.val j = 0 := by
    by_cases e : B.1 k.val < j
    · rw [b _ k.isLt j hj e, mul_zero]
    · rw [coeff, rectangle_in _ hi k.isLt]
      split
      · rw [a _ hi _ ‹_› (lt.trans_le (Nat.le_of_not_lt e)), zero_mul]
      · rw [zero_mul]
  rw [sum_eq_zero (fun k _ => term k), sub_zero]

theorem Last.unite (a : Last n w A) (b : Last n w B) (hw : w ≤ t) :
    Last (n+n) w (NR53.Elim.unite n w t A B) := by
  let D := (A.1,NR53.Elim.reduce n w t A.2 B)
  change Last (n+n) w (stack n t D B)
  apply halves
  · intro i hi j hj
    rw [(stack_top D B hi t).1, (stack_top D B hi t).2 j (hj.trans_le hw)]
    exact a.reduce b hw i hi j hj
  · intro i hi j hj
    rw [(stack_bottom D B hi t).1, (stack_bottom D B hi t).2 j (hj.trans_le hw)]
    exact b i hi j hj

theorem last_solve [DecidableEq F] (d : ℕ) (hw : w ≤ t) (X : Grid F) :
    Last (2^d) w (solve w t d X) := by
  induction d generalizing X with
  | zero =>
    intro i hi j hj lt
    have e : i = 0 := by simpa using hi
    subst i
    have z := rightmost w (X 0) j hj lt
    rw [solve, oneRow]
    simp only [rectangle_in _ (by decide : 0 < 1) (hj.trans_le hw), z, zero_div, ite_self]
  | succ d ih =>
    rw [solve, pow_succ, Nat.mul_two]
    exact (ih _).unite (ih _) hw

theorem last_eliminate [DecidableEq F] (hw : w ≤ t) (n : ℕ) (X : Grid F) :
    Last n w (eliminate n w t X) := by
  have le : n ≤ 2^depth n := Nat.le_pow_clog (by decide) n
  exact fun i hi => last_solve (depth n) (hw.trans (Nat.le_add_right _ _))
    (rectangle n t X) i (hi.trans_le le)

def pivot (n w : ℕ) (A : Table F) (i : ↥(live n w A)) : Fin w :=
  ⟨A.1 i.val.val,(live_iff _).mp i.property⟩

theorem tiers {W : Type} [Preorder W] (weight : Fin w → W) (order : Monotone weight)
    (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t) (b : Last n w A) :
    Tiers F (block n w X).col weight (pivot n w A) := by
  refine ⟨h.independent a hw, fun d => le_antisymm (above_comp_le _ _ _ _ _) ?_⟩
  apply above_le
  intro j hj
  let z := fun k : Fin n => fun i : Fin n => X i.val (label w A k.val)
  have e : (block n w X).col j = ∑ k : Fin n, A.2 k.val j.val • z k := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,block,Matrix.of_apply]
    exact (h.expand a hw j.isLt i.val i.isLt).trans
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  rw [e]
  apply Submodule.sum_mem
  intro k _
  by_cases u : A.1 k.val < w
  · by_cases p : A.1 k.val < j.val
    · rw [b _ k.isLt _ j.isLt p, zero_smul]
      exact Submodule.zero_mem _
    let y : ↥(live n w A) := ⟨k,(live_iff _).mpr u⟩
    have ge : j ≤ pivot n w A y := Nat.le_of_not_lt p
    have q : z k = (block n w X).col (pivot n w A y) := by
      ext i
      simp [z, label, u, block, pivot, y]
    rw [q]
    apply Submodule.smul_mem
    exact mem_above (w := weight ∘ pivot n w A) (y := y) F
      ((block n w X).col ∘ pivot n w A) (hj.trans (order ge))
  · rw [a.inactive _ k.isLt ((a.limit _ k.isLt).antisymm (Nat.le_of_not_lt u))
        _ j.isLt, zero_smul]
    exact Submodule.zero_mem _

theorem eliminate_tiers [DecidableEq F] {W : Type} [Preorder W]
    (weight : Fin w → W) (order : Monotone weight) (n : ℕ) (X : Grid F) :
    Tiers F (block n w X).col weight (pivot n w (eliminate n w w X)) := by
  obtain ⟨s,r⟩ := eliminate_spec (le_refl w) n X
  exact tiers weight order s r le_rfl (last_eliminate le_rfl _ _)

end NR15.Tier.Profile
