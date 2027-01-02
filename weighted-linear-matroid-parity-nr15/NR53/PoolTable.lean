import NR53.PoolPull
import NR53.BiForm

/-! Concrete table entries are the bilinear form applied to both substituted directions. This also covers a gate or a fixed pin. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable {V : Type} [AddCommGroup V] [Module F V]
  {U : Mem V} {u : V} {q : (Fin N → F) →ₗ[F] V}
  {p s : Fin N → ℤ} {h : Fin N} {L : Set (Fin N)} {w b : ℤ}
variable {r : Pool F} {W : Mem V} {a : V} {n : ℕ} {E : Grid F}
  {A : Form F V} {X : Type}

section

theorem fixed_coordinate {k : ℕ} (l : k < x.t) (o : x.o k = j)
    (u : v k = 1) (e : ∀ i < x.t, x.o i = j → i ≠ k → v i = 0) (U : Mem V) :
    Projects x U j v (U k) := by
  intro f
  unfold value
  rw [sum_eq_single_of_mem (⟨k,l⟩ : Fin x.t) (mem_univ _)]
  · simp [o,u]
  intro i _ d
  by_cases t : x.o i.val = j
  · simp [t,e _ i.isLt t (fun h => d (Fin.ext h))]
  simp [t]

def Encodes (x r : Pool F) (U W : Mem V) (A : Form F V) (E : Grid F) :=
  ∀ i < x.t, ∀ j < r.t, E i j = A.val (U i) (W j)

theorem Encodes.cell {l : Picks F X} {v : Picks F Y}
    (h : Encodes x r U W A E) (i j : Fin n)
    (a₁ : Projects x U i.val (l i.val).1 u) (b₁ : Projects r W j.val (v j.val).1 a) :
    table n x.t r.t x.o r.o E l v i j = A.val u a := by
  rw [table,Matrix.mul_assoc,Matrix.mul_apply]
  refine Eq.trans ?_ (a₁ (A.val.flip a))
  apply sum_congr rfl
  intro k _
  have t : (block x.t r.t E * weights r.t n 0 r.o v) k j = A.val (U k.val) a := by
    rw [Matrix.mul_apply,← b₁ (A.val (U k.val))]
    apply sum_congr rfl
    intro b _
    simp [block,weights,h k.val k.isLt b.val b.isLt]
  rw [t,mul_comm]
  simp [weights]

theorem bi_iff (M : Matrix (Fin n) (Fin n) F) : Regular (biForm M) ↔ IsUnit M := by
  rw [bi_regular,← Matrix.mulVec_injective_iff,Matrix.mulVec_injective_iff_isUnit]
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I F}
  {e : Fin n ⊕ Fin n ≃ I}

structure Sides (B : Matrix I I F) (e : Fin n ⊕ Fin n ≃ I) : Prop where
  left : ∀ i j, B (e (.inl i)) (e (.inl j)) = 0
  right : ∀ i j, B (e (.inr i)) (e (.inr j)) = 0

theorem Sides.check {M : Matrix (Fin n) (Fin n) F} (s : Sides B e) (b : Alt B)
    (r : ∀ i j, M i j = B (e (.inl i)) (e (.inr j))) :
    Regular B ↔ IsUnit M := by
  have u : B.submatrix e e = biForm M := by
    ext (i|i) (j|j)
    · exact s.left _ _
    · exact (r i j).symm
    · exact (b.entry _ _).trans (congrArg Neg.neg (r j i).symm)
    · exact s.right _ _
  rw [← bi_iff,← u,regular_iff,regular_iff,Matrix.isUnit_submatrix_equiv]

end

/-! Bipartiteness is inherited by arbitrary scalar choices on a side. A single rectangular table therefore tests regularity on the prescribed set of axes. -/
section

theorem Projects.zero {f : V →ₗ[F] F} (p : Projects x U j v u)
    (z : ∀ i < x.t, f (U i) = 0) : f u = 0 := by
  rw [← p f]
  apply sum_eq_zero
  intro k _
  rw [Function.comp_apply,z _ k.isLt,zero_mul]

theorem Projects.orthogonal {k : ℕ} {y : Mem F} (p : Projects x U j v u)
    (m : Projects x U k y a) (z : ∀ i < x.t, ∀ j < x.t, A.val (U i) (U j) = 0) :
    A.val u a = 0 := by
  apply p.zero (f:=A.val.flip a)
  intro i b
  exact m.zero (z i b)

structure Display (x r : Pool F) (U W : Mem V) (A : Form F V) (E : Grid F) : Prop where
  contacts : Encodes x r U W A E
  left : ∀ i < x.t, ∀ j < x.t, A.val (U i) (U j) = 0
  right : ∀ i < r.t, ∀ j < r.t, A.val (W i) (W j) = 0

variable {I : Type} [Fintype I] [DecidableEq I] {e : Fin n ⊕ Fin n ≃ I}
  {l : Picks F X} {y : Picks F Y} {f : I → V}

structure Shows (x r : Pool F) (U W : Mem V) (e : Fin n ⊕ Fin n ≃ I)
    (l : Picks F X) (y : Picks F Y) (f : I → V) : Prop where
  left : ∀ i : Fin n, Projects x U i.val (l i.val).1 (f (e (.inl i)))
  right : ∀ i : Fin n, Projects r W i.val (y i.val).1 (f (e (.inr i)))

theorem Display.regular (h : Display x r U W A E) (s : Shows x r U W e l y f) :
    Regular (A.table f) ↔ IsUnit (table n x.t r.t x.o r.o E l y) := by
  have v : Sides (A.table f) e :=
    ⟨fun i j => (s.left i).orthogonal (s.left j) h.left,
     fun i j => (s.right i).orthogonal (s.right j) h.right⟩
  exact v.check (A.table_alt f) (fun i j => h.contacts.cell i j (s.left i) (s.right j))

end

end Pool

end NR53.Substitute
