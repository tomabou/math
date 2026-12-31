import Rank2.Static.Limit
import Rank2.Precision.Walk

/-! The dense interface allocates new arrays of scalar entries and of
individual row or matrix handles. Tests are still scalar zero tests.
No arbitrary finite labels and no operations on whole arrays. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code Precision

inductive SingleCell : Wire → Prop where
  | scalar : SingleCell Scalar
  | handle {r : ℕ} {B : Wire} : SingleCell (Table (Fin r) B)

inductive Checked (N : ℕ) : {A B : Wire} → Code A B → Prop where
  | plain {A B : Wire} {q : Code A B} : Normal.Simple N q → Checked N q
  | seq {A B C : Wire} {p : Code A B} {q : Code B C} :
      Checked N p → Checked N q → Checked N (.seq p q)
  | pair {A B C : Wire} {p : Code A B} {q : Code A C} :
      Checked N p → Checked N q → Checked N (.pair p q)
  | branch {A B : Wire} {v : Code A Scalar} {p q : Code A B} :
      Normal.Simple N v → Checked N p → Checked N q → Checked N (.cond v.isZero p q)
  | build {A B : Wire} {r : ℕ} {p : Fin r → Code A B} :
      r ≤ N → SingleCell B → (∀ i, Checked N (p i)) → Checked N (.tab p)

variable {N b r : ℕ} {A B : Wire} {p : Code A B}

theorem Checked.walk (h : Checked N p) (hn : N.size ≤ b) {x : A ℚ}
    (hx : Stored b A x) (hp : (p.run bits x).peak ≤ b) :
    Walk b p x ∧ Stored b B (p.run bits x).val := by
  induction h with
  | plain h => exact Precision.walk h hn hx hp
  | seq _ _ ih jh =>
    rw [Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh hv hp.2
    exact ⟨⟨hu,hw⟩,hr⟩
  | pair _ _ ih jh =>
    simp only [Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh hx hp.2.1
    exact ⟨⟨hu,hw⟩,hv,hr⟩
  | @branch A B t p q ht _ _ ih jh =>
    simp only [Walk,Code.run,Run.bind_peak,Run.bind_val,Run.step,
      Nat.zero_max,Nat.max_zero,max_le_iff] at hp ⊢
    have hu := (Precision.walk ht hn hx hp.1).1
    by_cases hc : (t.run bits x).val = 0 <;> simp only [decide_eq_true_eq,hc,↓reduceIte] at hp ⊢
    · obtain ⟨hw,hr⟩ := ih hx hp.2
      exact ⟨⟨hu,hw⟩,hr⟩
    · obtain ⟨hw,hr⟩ := jh hx hp.2
      exact ⟨⟨hu,hw⟩,hr⟩
  | build _ _ _ ih =>
    rw [Code.run] at hp
    have hm := fun i => ih i hx ((Finset.le_sup (Finset.mem_univ i)).trans hp)
    exact ⟨fun i => (hm i).1,fun i => (hm i).2⟩

theorem tab_longest {p : Fin r → Code A B} (h : ∀ i, (p i).longest ≤ b) :
    (Code.tab p).longest ≤ r * (b+2) := by
  rw [longest]
  exact (Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (h i) 2)).trans
    (by simp)

end Rank2.Audit.Dense
