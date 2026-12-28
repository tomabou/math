import GMP.Near.Short.Search

/-!
# Preparing the common small predecessor tables
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed GMP.Near.Micro

abbrev Sizes := ℕ × ℕ

def tables : Sizes → Run Pred.Catalog :=
  Fixed.both (fun w => build w.1) (fun w => Guide.generate w.2)

theorem checkedTables : Checked Bit (fun v => keep v (tables v)) :=
  checkedBoth (checkedLeft checkedBuild) (checkedRight Guide.checkedGenerate)

def universal (s A d : ℕ) :=
  (s+A+1)^d * (span s + Guide.capacity (Guide.header A)+2)

theorem enlarged {k b x y d e : ℕ} (lb : b ≤ y) (eq : x+1 ≤ k) (le : d ≤ e) (c : ℕ) :
    c*(b+1)^d*(x+1) ≤ c*((y+1)^e*k) := by
  rw [Nat.mul_assoc]
  have h := Nat.pow_le_pow_left (Nat.add_le_add_right lb 1) d
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (h.trans (Nat.pow_le_pow_right (Nat.succ_pos _) le)) eq)

theorem tables_spec : ∃ c d, ∀ s A,
    Pred.Valid s A (tables (s,A)).1 ∧ (tables (s,A)).2 ≤ c*universal s A d := by
  obtain ⟨C,D,small⟩ := build_spec
  obtain ⟨H,J,full⟩ := Guide.generate_spec
  refine ⟨C+H+2,D+J,?_⟩
  intro s A
  obtain ⟨chip,price⟩ := small s
  obtain ⟨guide,pay⟩ := full A
  have one : (build s).2 ≤ C*universal s A (D+J) :=
    price.trans (enlarged (Nat.le_add_right s A) (by omega) (Nat.le_add_right D J) _)
  have two : (Guide.generate A).2 ≤ H*universal s A (D+J) :=
    pay.trans (enlarged (Nat.le_add_left A s) (by omega) (Nat.le_add_left J D) _)
  have pos : 0 < universal s A (D+J) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _)
  refine ⟨⟨chip,guide⟩,?_⟩
  simp only [tables,Fixed.both,Cost.bind,ret,Nat.add_mul]
  omega

end GMP.Near.Short
