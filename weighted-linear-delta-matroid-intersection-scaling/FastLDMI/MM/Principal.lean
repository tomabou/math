import FastLDMI.MM.Report
import LDMI.Hole

/-!
Principal pivot as a change of coordinates on the graph of a linear
map. The first matrix of rows represents the inputs after the swap,
and the second represents the outputs. The independence test is a
linear scan of the diagonal of the column projector.
-/

namespace FastLDMI.MM.Schur
open Matrix Finset LDMI

variable {F : Type} [Field F] {m : ℕ} {b : Flags m} {A B D G : Sq F m}

def mask (b : Flags m) : Finset (Fin m) := univ.filter fun i => b i = true

@[simp] theorem mem_mask {i : Fin m} : i ∈ mask b ↔ b i = true := by
  simp [mask]

def coordinates (b : Flags m) (A : Sq F m) : Sq F m :=
  Matrix.of fun i j => if b i then A i j else (1 : Sq F m) i j

def partners (b : Flags m) (A : Sq F m) : Sq F m :=
  Matrix.of fun i j => if b i then (1 : Sq F m) i j else A i j

theorem mv_one (v : Fin m → F) : mv (1 : Sq F m) v = v :=
  Matrix.one_mulVec _

theorem mv_mul (A B : Sq F m) (v : Fin m → F) :
    mv (A*B) v = mv A (mv B v) := (Matrix.mulVec_mulVec v A B).symm

theorem mv_coordinates (b : Flags m) (A : Sq F m) (v : Fin m → F) :
    mv (coordinates b A) v = swapOn (mask b) v (mv A v) := by
  funext i
  cases e : b i <;> simp [mv,coordinates,e,swapOn,Matrix.one_apply]

theorem mv_partners (b : Flags m) (A : Sq F m) (v : Fin m → F) :
    mv (partners b A) v = swapOn (mask b) (mv A v) v := by
  funext i
  cases e : b i <;> simp [mv,partners,e,swapOn,Matrix.one_apply]

theorem null_iff (b : Flags m) (A : Sq F m) (v : Fin m → F) :
    Null A (mask b) v ↔ mv (coordinates b A) v = 0 := by
  rw [mv_coordinates]
  constructor
  · rintro ⟨out, inside⟩
    funext i
    rw [swapOn]
    split
    · exact inside i (by assumption)
    · exact out i (by assumption)
  · intro h
    constructor
    · intro i hi
      simpa only [swapOn, if_neg hi, Pi.zero_apply] using congrFun h i
    · intro i hi
      simpa only [swapOn, if_pos hi, Pi.zero_apply] using congrFun h i

theorem regular_iff (p : Profile (coordinates b A) G) :
    Reg A (mask b) ↔ G * coordinates b A = 1 := by
  constructor
  · intro hr
    have e : coordinates b A * (G * coordinates b A - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, p.original, Matrix.mul_one, sub_self]
    apply sub_eq_zero.mp
    ext i j
    apply hr (fun k => (G * coordinates b A - 1) k j) _ i
    rw [null_iff]
    funext l
    exact congrArg (fun x : Sq F m => x l j) e
  · intro hg v hv i
    have z := (null_iff b A v).mp hv
    have e : mv (G * coordinates b A) v = 0 := by
      rw [mv_mul,z]
      exact Matrix.mulVec_zero G
    rw [hg,mv_one] at e
    exact congrFun e i

theorem pivot_of_inverse (hg : G * coordinates b A = 1) :
    LDMI.Pivot A (mask b) (partners b A * G) := by
  intro v
  rw [← mv_coordinates, ← mv_partners, ← mv_mul, Matrix.mul_assoc, hg, Matrix.mul_one]

/-- The principal pivot is unique. This transports alternation even over
fields of characteristic two. -/
theorem pivot_alt (a : Alt A) (r : Reg A (mask b)) (p : LDMI.Pivot A (mask b) B) :
    Alt B := by
  obtain ⟨C,c,q⟩ := r.pivot a
  have t : LDMI.Pivot C ∅ B := by simpa using (q.symm a c).comp p
  have e : mv B = mv C := by
    funext v
    simpa using t v
  have eq (i j : Fin m) : B i j = C i j := by
    simpa using congrFun (congrFun e (LDMI.basis j)) i
  exact ⟨fun i => (eq i i).trans (c.diag _),fun i j => by rw [eq,eq,c.skew]⟩

theorem pivot_left {S : Finset (Fin m)} (p : LDMI.Pivot A S B)
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ k ∈ S, B i k * A k j = (1 : Sq F m) i j := by
  let w := swapOn S (LDMI.basis j) (mv A (LDMI.basis j))
  have supp : Supp S w := by
    intro k hk
    have ne : k ≠ j := by rintro rfl; exact hk hj
    simp [w,swapOn,hk,LDMI.basis,ne]
  calc
    _ = ∑ k ∈ S, B i k * w k := by
      apply sum_congr rfl
      intro k hk
      simp [w,swapOn,hk]
    _ = mv B w i := (mv_sum B supp i).symm
    _ = _ := by
      dsimp [w]
      rw [p (LDMI.basis j),swapOn,if_pos hi]
      rfl

/-- Both orders of multiplication of the two principal submatrices
give the identity. No extraction or inversion is used in the test. -/
structure PrincipalInverse (A : Sq F m) (S : Finset (Fin m)) (B : Sq F m) : Prop where
  left : ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ S, B i k * A k j = (1 : Sq F m) i j
  right : ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ S, A i k * B k j = (1 : Sq F m) i j

theorem principal_inverse {S : Finset (Fin m)} (a : Alt A) (c : Alt B) (p : LDMI.Pivot A S B) :
    PrincipalInverse A S B where
  left _ hi _ hj := pivot_left p hi hj
  right _ hi _ hj := pivot_left (p.symm a c) hi hj

variable [DecidableEq F]

theorem Front.all_iff (p : Front D G) :
    (∀ i, diagonalBits (D * G) i = true) ↔ D * G = 1 := by
  constructor
  · intro h
    exact Matrix.ext fun i j => p.kept (h i) j
  · intro h i
    simp [diagonalBits,h]

theorem Profile.full (p : Profile (coordinates b A) G) :
    (∀ i, diagonalBits (G * coordinates b A) i = true) ↔ Reg A (mask b) := by
  rw [regular_iff p]
  have h := p.cols.all_iff
  rw [← Matrix.transpose_mul] at h
  rw [← Matrix.transpose_one (n := Fin m) (α := F), Matrix.transpose_inj] at h
  exact h

end FastLDMI.MM.Schur
