import GMP.Near.Tiny.Build

/-!
# Numerical rebuilding cost

There is one numerical test per candidate cell and copy. The
number of candidate cells depends only on the cut budget.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

def rebuilding (d : Shape) (n l P : ℕ) :=
  n*(l+1)*(cells d*(P+1))+1

theorem cell_lower (d : Shape) : d.2+1 ≤ cells d := by
  simpa only [cells,unitSize,Nat.succ_eq_add_one,Nat.pow_one] using
    (Nat.pow_le_pow_right (Nat.succ_pos d.2) (by decide : 1 ≤ 4))

private theorem unit_cost {k c : ℕ} (le : k+1 ≤ c) (P H Q D : ℕ) :
    H*(k*4+1)+7 ≤ (c*(P+1))*(H*4+7) ∧
    Q+(D+c*(P+D))+1+7 ≤ (c*(P+1))*(Q+D*2+9) := by
  let r := c*(P+1)
  have a : c ≤ r := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
  have pos : 0 < r := by omega
  constructor
  · have h := Nat.mul_le_mul_left H (show k*4+1 ≤ r*4 by omega)
    rw [Nat.mul_left_comm H r 4,← Nat.mul_assoc] at h
    change _ ≤ r*(H*4+7)
    rw [Nat.mul_add r,← Nat.mul_assoc r H]
    omega
  have hq := Nat.le_mul_of_pos_left Q pos
  have hd := Nat.le_mul_of_pos_left D pos
  have h := Nat.mul_le_mul_right D a
  have hp : c*P ≤ r := Nat.mul_le_mul_left c (Nat.le_succ _)
  change _ ≤ r*(Q+D*2+9)
  rw [Nat.mul_add c,Nat.mul_add r,Nat.mul_add r,← Nat.mul_assoc r D]
  omega

private theorem both_cost (d : Shape) (n l P A H B D Q : ℕ) :
    A+n*(H*(d.2*4+1)+7)+(B+n*l*(Q+(D+cells d*(P+D))+1+7)+1)+1 ≤
      (A+B+2+(H*4+7)+(Q+D*2+9))*rebuilding d n l P := by
  obtain ⟨u,v⟩ := unit_cost (cell_lower d) P H Q D
  let r := n*(l+1)*(cells d*(P+1))
  have hu := Nat.mul_le_mul (Nat.le_mul_of_pos_right n (Nat.succ_pos l)) u
  have hv := Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.le_succ l)) v
  rw [← Nat.mul_assoc] at hu hv
  simp only [Nat.succ_eq_add_one] at hu hv
  change _ ≤ _*(r+1)
  rw [Nat.mul_succ _ r,Nat.mul_comm _ r,Nat.mul_add r,Nat.mul_add r]
  unfold r
  omega

theorem compile_spec {E : Type} (k : ℕ) (g : Bins.Gate E) : ∃ C, ∀ y z p U S P e,
    Planned k y z p → Short.Menu.Tests U (Bins.file z) S g P → S.valid e →
    let r := compile k g ((e,p),U.copies)
    Compiled k p U r.1 ∧ r.2 ≤ C*rebuilding p.1 (owners p) U.copies P := by
  obtain ⟨A,H,cuts⟩ := buildCuts_spec k
  obtain ⟨B,D,Q,masks⟩ := buildMasks_spec k g
  refine ⟨A+B+2+(H*4+7)+(Q+D*2+9),?_⟩
  intro y z p U S P e h test valid
  obtain ⟨u,a⟩ := cuts y z p h
  obtain ⟨v,b⟩ := masks y z p U S P e h test valid
  refine ⟨⟨u,v⟩,?_⟩
  simp only [compile,Fixed.both,Cost.bind,ret,keep]
  exact (Nat.add_le_add_right (Nat.add_le_add a (Nat.add_le_add_right b 1)) 1).trans
    (both_cost _ _ _ _ _ _ _ _ _)

end GMP.Near.Tiny
