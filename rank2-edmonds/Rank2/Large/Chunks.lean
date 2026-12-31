import Rank2.Large.Obtain

/-! A fixed partition of the left endpoint into short row panels.
Missing entries of the last panel are zero. For a final simultaneous
rank bound it suffices to have a certificate for each panel, possibly
obtained at different successful times. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Chunks
open Matrix Finset Module Submodule Run Code

variable {m n w b N : ℕ} {I U T J K : Type} [Field K] [Fintype I] [Fintype U] [Fintype T]
  [Fintype J] [DecidableEq I] {g : Gauge K} {V : Submodule K (Line m → K)}
  {L : Matrix I (Line m) K} {A : Matrix I T K} {Z : Matrix T J K}
  {f : I ↪ Fin n × U} {c : Fin n} {S : Finset T} {D : Finset U}
  {P : Matrix U U K}

open Classical in
def part (f : I ↪ Fin n × U) (c : Fin n) (A : Matrix I T K) : Matrix U T K :=
  Matrix.of fun i j => if h : ∃ t, f t = (c,i) then A h.choose j else 0

omit [Fintype U] [Fintype T] [DecidableEq I] in
theorem part_at (f : I ↪ Fin n × U) (A : Matrix I T K) (i : I) (j : T) :
    part f (f i).1 A (f i).2 j = A i j := by
  have h : ∃ t, f t = ((f i).1,(f i).2) := ⟨i,rfl⟩
  simp only [part,Matrix.of_apply,dite_eq_left h,f.injective (show f h.choose = f i from h.choose_spec)]

omit [Fintype U] [Fintype J] [DecidableEq I] in
theorem part_mul (f : I ↪ Fin n × U) (c : Fin n) (A : Matrix I T K) (Z : Matrix T J K) :
    part f c A * Z = part f c (A*Z) := by
  ext i j
  simp only [Matrix.mul_apply,part,of_apply]
  split <;> simp

omit [Fintype U] [Fintype T] in
theorem part_via (f : I ↪ Fin n × U) (c : Fin n) (A : Matrix I T K) :
    part f c A = part f c (1 : Matrix I I K) * A := by rw [part_mul,Matrix.one_mul]

omit [Fintype U] [Fintype T] [DecidableEq I] in
theorem part_small (ha : Small g b A) (hb : 2 ≤ b) (f : I ↪ Fin n × U) (c : Fin n) :
    Small g b (part f c A) := by
  intro i j
  rw [part,of_apply]
  split
  · exact ha _ _
  · exact (height_zero _).trans hb

def restore (f : I ↪ Fin n × U) (c : Fin n) (K : Type) [Field K] [DecidableEq U] :=
  Matrix.of fun i j => if (f i).1 = c then (1 : Matrix U U K) (f i).2 j else 0

omit [Fintype T] [DecidableEq I] in
theorem restore_sum [DecidableEq U] (f : I ↪ Fin n × U) (A : Matrix I T K) :
    ∑ c, restore f c K * part f c A = A := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (f i).1 (mem_univ _)]
  · have he := congrFun (congrFun (Matrix.one_mul (part f (f i).1 A)) (f i).2) j
    rw [Matrix.mul_apply,part_at] at he
    simpa only [Matrix.mul_apply,restore,Matrix.of_apply,↓reduceIte] using he
  · intro c _ hc
    simp [Matrix.mul_apply,restore,Ne.symm hc]

omit [DecidableEq I] in
theorem rank_bound [DecidableEq U] (h : ∀ c, (part f c A).rank ≤ w) : A.rank ≤ n*w := by
  have hs (s : Finset (Fin n)) :
      (∑ c ∈ s, restore f c K * part f c A).rank ≤ s.card*w := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (s.card*w)]
      exact (rank_sum_le ..).trans (Nat.add_le_add ((rank_mul_le_right ..).trans (h i)) ih)
  simpa [restore_sum] using hs univ

omit [DecidableEq I] in
theorem combine [DecidableEq U] (h : ∀ c, LeftCost (part f c L) V w) :
    LeftCost L V (n*w) := by
  intro Z hz
  apply rank_bound (f := f)
  intro c
  rw [← part_mul]
  exact h c Z hz

omit [DecidableEq I] in
theorem paid {S : Finset (Line m)} (hp : Chart P D (space (part f c L) S))
    (hr : Rows (P*part f c L) V) (hw : S.card ≤ w) : LeftCost (part f c L) V w := by
  intro Z hz
  have hh := (rows_ann _ _).mp (hr.mono hz)
  have ht := projection_bound (part f c L*Z) P
  rw [← Matrix.mul_assoc,hh,Matrix.rank_zero,zero_add,hp.kernel] at ht
  exact ht.trans (((cols (part f c L)).size _).trans hw)

end Rank2.Large.Chunks
