import Rank2.Arrays

/-! Interpreting an integral bilinear rank witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM

abbrev Cell (i j : ℕ) := Fin i × Fin j

structure Formula (i j k r : ℕ) where
  a : Fin r → Cell i k → ℤ
  b : Fin r → Cell k j → ℤ
  c : Fin r → Cell i j → ℤ
  identity : ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

namespace Formula
variable {i j k r : ℕ} (F : Formula i j k r)

def Bounded (L : ℕ) : Prop :=
  (∀ l x, (F.a l x).natAbs ≤ L) ∧ (∀ l y, (F.b l y).natAbs ≤ L) ∧
    ∀ l z, (F.c l z).natAbs ≤ L

theorem exists_bound : ∃ L, F.Bounded L := by
  let mx {I : Type} [Fintype I] (u : Fin r → I → ℤ) :=
    Finset.univ.sup fun l => Finset.univ.sup fun x => (u l x).natAbs
  have hu {I : Type} [Fintype I] (u : Fin r → I → ℤ) (l : Fin r) (x : I) :
      (u l x).natAbs ≤ mx u := by
    unfold mx
    exact (Finset.le_sup (f := fun x => (u l x).natAbs) (Finset.mem_univ x)).trans
      (Finset.le_sup (f := fun l => Finset.univ.sup fun x => (u l x).natAbs)
        (Finset.mem_univ l))
  refine ⟨mx F.a + mx F.b + mx F.c, fun l x => (hu F.a l x).trans (by omega),
    fun l x => (hu F.b l x).trans (by omega), fun l x => (hu F.c l x).trans (by omega)⟩

variable {K : Type} [Field K]

theorem scalar (z : Cell i j) (A : Cell i k → K) (B : Cell k j → K) :
    (∑ l : Fin r, (F.c l z : K) * ((∑ x, (F.a l x : K)*A x) * (∑ y, (F.b l y : K)*B y))) =
      ∑ t, A (z.1,t) * B (t,z.2) := by
  have hid (x : Cell i k) (y : Cell k j) :
      (∑ l, (F.a l x : K) * (F.b l y : K) * (F.c l z : K)) =
        if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite, Int.cast_zero, Int.cast_one] using
      congrArg (fun w : ℤ => (w : K)) (F.identity x y z)
  calc
    _ = ∑ l, ∑ x, ∑ y,
        ((F.a l x : K)*(F.b l y : K)*(F.c l z : K))*(A x*B y) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then (1:K) else 0) *
        (A x*B y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, hid]
    _ = _ := by
      simp [Fintype.sum_prod_type, ite_and, ite_mul]

variable {I J S : Type} [Fintype S]

def mix {a b : ℕ} (d : Cell a b → ℤ) (M : Matrix (Fin a × I) (Fin b × J) K) :
    Matrix I J K :=
  Matrix.of fun i j => ∑ x, (d x : K) * M (x.1,i) (x.2,j)

def join (F : Formula i j k r) (P : Fin r → Matrix I J K) :
    Matrix (Fin i × I) (Fin j × J) K :=
  Matrix.of fun u v => ∑ l, (F.c l (u.1,v.1) : K) * P l u.2 v.2

theorem multiply (A : Matrix (Fin i × I) (Fin k × S) K)
    (B : Matrix (Fin k × S) (Fin j × J) K) :
    F.join (fun l => mix (F.a l) A * mix (F.b l) B) = A * B := by
  ext u v
  simp only [join, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := Fin k))]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact F.scalar (u.1,v.1) (fun x => A (x.1,u.2) (x.2,t)) (fun y => B (y.1,t) (y.2,v.2))

end Formula
end Rank2.MM
