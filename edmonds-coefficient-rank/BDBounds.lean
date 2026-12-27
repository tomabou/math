import BDLines

/-!
# Degree bound for the tensor tests on a line

All singular points are counted among the exceptions. No division is
used to form the univariate verification polynomials.
-/

open Polynomial
set_option autoImplicit false
noncomputable section
namespace BoundedRank
variable {F : Type} [Field F] {d h n : ℕ}

def cost (d n h : ℕ) : ℕ := n*d + h*(n*d+1)

lemma cost_mono {i j : ℕ} (le : i ≤ j) : cost d n i ≤ cost d n j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

def line (z w : Point n F) : Point n F[X] :=
  fun i => C (z i) + X * C (w i)

lemma line_eval (z w : Point n F) (t : F) : (evalRingHom t) ∘ line z w = z + t • w := by
  funext i
  simp [line,smul_eq_mul]
  exact mul_comm _ _

lemma line_degree (z w : Point n F) (i : Fin n) : (line z w i).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · apply natDegree_mul_le.trans
    simp

lemma line_gate (D : Data d n F) (z w : Point n F) (i j : Row d n) :
    (gate (C ∘ D) (line z w) i j).natDegree ≤ 1 := by
  simp only [gate, Matrix.sub_apply, drive, Matrix.diagonal_mul,
    square, Matrix.of_apply, Function.comp_apply]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [Matrix.one_apply]
    split <;> simp
  · apply natDegree_mul_le.trans
    simpa using line_degree z w i.1

lemma line_det (D : Data d n F) (z w : Point n F) :
    (gate (C ∘ D) (line z w)).det.natDegree ≤ n*d := by
  simpa [Row] using detDegree _ (line_gate D z w)

lemma line_slot (D : Data d n F) (z w : Point n F) (a : OI.Slot d n) :
    (slot (gate (C ∘ D) (line z w)).det (numer (C ∘ D) (line z w)) a).natDegree ≤ n*d+1 := by
  rcases a with _|⟨i,j⟩
  · exact (line_det D z w).trans (Nat.le_succ _)
  simp only [slot, numer, drive, Matrix.mul_diagonal]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add _ (line_degree z w _)
  simpa [Row] using adjDegree _ (line_gate D z w) i j

lemma line_cleared (D : Data d n F) (z w : Point n F) (p : OI.Slots d h n) :
    (cleared h (C ∘ D) (line z w) p).natDegree ≤ cost d n h := by
  unfold cleared
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (line_det D z w)
  apply (natDegree_prod_le _ _).trans
  simpa using (Finset.sum_le_card_nsmul Finset.univ
      (fun i => (slot (gate (C ∘ D) (line z w)).det (numer (C ∘ D) (line z w)) (p i)).natDegree)
      (n*d+1) (fun i _ => line_slot _ _ _ _))

def line_test (D : Data d n F) (L : Covec d h n F) (z w : Point n F) : F[X] := by
  classical
  exact ∑ p, C (L (Pi.single p 1)) * cleared h (C ∘ D) (line z w) p

lemma line_test_degree (D : Data d n F) (L : Covec d h n F) (z w : Point n F) :
    (line_test D L z w).natDegree ≤ cost d n h := by
  unfold line_test
  apply natDegree_sum_le_of_forall_le
  intro p _
  apply natDegree_mul_le.trans
  simpa using line_cleared D z w p

lemma line_test_eval (D : Data d n F) (L : Covec d h n F) (z w : Point n F) (t : F) :
    (line_test D L z w).eval t = L (cleared h D (z + t • w)) := by
  classical
  have A : evalRingHom t ∘ (C ∘ D) = D := by funext p; simp
  change evalRingHom t (line_test D L z w) = _
  rw [linear_value]
  simp only [line_test, map_sum, map_mul, map_cleared, A, line_eval]
  simp

def Hit (D : Data d n F) (g : Block d n F → F) (x : Point n F) : Prop :=
  Reg D x ∧ g (resp D x) ≠ 0

theorem Fits.along (D : Data d n F) {g : Block d n F → F} (a : Fits h g) :
    Along (cost d n h) (Hit D g) := by
  obtain ⟨L,e⟩ := a
  intro z w c nz
  have hx (t : F) : Hit D g (z + t • w) ↔ (line_test D L z w).eval t ≠ 0 := by
    rw [Hit, e, ← hit_witness, eval_witness, line_test_eval]
  exact (poly_nonzero _ (line_test_degree D L z w) ((hx c).mp nz)).mono
    (fun t => (hx t).mpr)

lemma along_reg (D : Data d n F) : Along (cost d n 0) (Reg D) := by
  intro z w c ok
  exact ((Fits.scalar 0 (1 : F)).along D z w c ⟨ok,one_ne_zero⟩).mono (fun _ h => h.1)

end BoundedRank
