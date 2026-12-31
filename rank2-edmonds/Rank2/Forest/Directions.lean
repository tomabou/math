import Rank2.Forest.Two
import Rank2.Internal.Moments

/-!
# One- and two-variable conditions along the forest

We allow any family of probes. The distinguished probe b need not
belong to the family. This gives the same implications for actual
columns, for chosen linear combinations and for the sparse set of
columns from the recorded certificates.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K H : Type} [Field K] {s : Support m} {i j : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K} {R : H → Right m K}

/-- Every point in the active support has a nonzero distinguished input. -/
def Live (s : Support m) (b : Right m K) : Prop :=
  ∀ i, s i = true → col b i ≠ 0

/-- The two sets of local tests that a row must pass. -/
structure Tests (s : Support m) (a : Left m K) (C : Mid m K)
    (b : Right m K) (R : H → Right m K) : Prop where
  live : Live s b
  main : Local a C b s
  probes : ∀ c, Local a C (R c) s

/-- Directional determinant used for (13). -/
def Witness (C : Mid m K) (R : H → Right m K) (i j : Fin m) : Prop :=
  ∃ c d, wedge (col (R c) i) (block C i j * col (R d) j) ≠ 0

/-- The two cases j=0,1 in the external exclusion witness (15). -/
def Exterior (C : Mid m K) (R : H → Right m K) (i j : Fin m) : Prop :=
  Witness C R i j ∨
    ∃ c d, wedge (col (R c) i) (block C i j * (block C j j * col (R d) j)) ≠ 0

def Arc (C : Mid m K) (R : H → Right m K) (i j : Fin m) : Prop :=
  i ≠ j ∧ Witness C R i j ∧ Witness C R j i

theorem Arc.symm (h : Arc C R i j) : Arc C R j i := ⟨h.1.symm,h.2.2,h.2.1⟩

def orient (C : Mid m K) (b : Right m K) (i j : Fin m) :=
  wedge (col b i) (block C i j * col b j)

theorem hit_scale {x : K} (e : row a i = x • perp (col b i)) (C : Mid m K) (j : Fin m) :
    hit a C b i j = x * orient C b i j := by
  rw [hit,e,Matrix.mul_assoc,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem hit_column {x : K} {b' : Right m K} (a : Left m K) (C : Mid m K) (i : Fin m)
    (e : col b' j = x • col b j) : hit a C b' i j = x * hit a C b i j := by
  rw [hit,e,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  rfl

namespace Tests

theorem kernel_row (h : Tests s a C b R) (hi : s i = true) :
    ∃ x : K, row a i = x • perp (col b i) :=
  (kernel (h.live i hi)).mp (h.main.single i hi).first

theorem kernel_row_ne (h : Tests s a C b R) (hi : s i = true) (ha : row a i ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ row a i = x • perp (col b i) :=
  kernel_ne ha (h.live i hi) (h.main.single i hi).first

theorem column (h : Tests s a C b R) (hi : s i = true) (ha : row a i ≠ 0) (c : H) :
    ∃ y : K, col (R c) i = y • col b i :=
  (parallel (h.live i hi)).mp
    ((same_kernel ha (h.live i hi) (h.main.single i hi).first).mp
      ((h.probes c).single i hi).first)

theorem diagonal (h : Tests s a C b R) (hi : s i = true) (ha : row a i ≠ 0) :
    ∃ y : K, block C i i * col b i = y • col b i := by
  have e := (h.main.single i hi).second
  rw [hit,Matrix.mul_assoc] at e
  exact (parallel (h.live i hi)).mp
    ((same_kernel ha (h.live i hi) (h.main.single i hi).first).mp e)

theorem obstruct (h : Tests s a C b R) (hi : s i = true) (ha : row a i ≠ 0)
    (c : H) {v : Vec K} (hv : (row a i * v) () () = 0) :
    wedge (col (R c) i) v = 0 := by
  obtain ⟨x,hx⟩ := h.column hi ha c
  rw [hx,smul_wedge,(same_kernel ha (h.live i hi) (h.main.single i hi).first).mp hv,mul_zero]

theorem forbid_self (h : Tests s a C b R) (hi : s i = true)
    (hw : Witness C R i i) : row a i = 0 := by
  by_contra ha
  obtain ⟨c,d,he⟩ := hw
  apply he
  apply h.obstruct hi ha c
  rw [← Matrix.mul_assoc]
  exact ((h.probes d).single i hi).second

/-- If the far-end row is zero, the mixed quadratic and cubic coefficients
of each probe force both exterior determinants to vanish. -/
theorem propagate (h : Tests s a C b R) (hi : s i = true) (hj : s j = true)
    (he : Exterior C R i j) (ha : row a i ≠ 0) : row a j ≠ 0 := by
  intro hz
  have hij : i ≠ j := fun e => ha (by rw [e,hz])
  rcases he with ⟨c,d,hcd⟩ | ⟨c,d,hcd⟩
  · apply hcd
    apply h.obstruct hi ha c
    have e := ((h.probes d).pair i j hij hi hj).ij
    rw [mixed,hit,hit,hz,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_apply,add_zero,
      Matrix.mul_assoc] at e
    exact e
  · apply hcd
    apply h.obstruct hi ha c
    have e := ((h.probes d).pair i j hij hi hj).ijj
    simp only [cubic,triple,hz,Matrix.zero_mul,Matrix.zero_apply,zero_add,Matrix.mul_assoc] at e
    exact e

theorem nonzero (h : Tests s a C b R) (hi : s i = true) (hj : s j = true)
    (he : Exterior C R i j) (ha : row a i ≠ 0) : orient C b i j ≠ 0 := by
  have ha' := h.propagate hi hj he ha
  intro hz
  unfold orient at hz
  rcases he with ⟨c,d,hcd⟩ | ⟨c,d,hcd⟩
  · obtain ⟨x,hx⟩ := h.column hi ha c
    obtain ⟨y,hy⟩ := h.column hj ha' d
    apply hcd
    rw [hx,hy,Matrix.mul_smul,smul_wedge,wedge_smul,hz,mul_zero,mul_zero]
  · obtain ⟨x,hx⟩ := h.column hi ha c
    obtain ⟨y,hy⟩ := h.column hj ha' d
    obtain ⟨z,hz'⟩ := h.diagonal hj ha'
    apply hcd
    rw [hx,hy,Matrix.mul_smul,hz',Matrix.mul_smul,Matrix.mul_smul,
      smul_wedge,wedge_smul,wedge_smul,hz,mul_zero,mul_zero,mul_zero]

theorem hit_ne (h : Tests s a C b R) (hi : s i = true) (hj : s j = true)
    (he : Exterior C R i j) (ha : row a i ≠ 0) : hit a C b i j ≠ 0 := by
  obtain ⟨x,hx,e⟩ := h.kernel_row_ne hi ha
  rw [hit_scale e]
  exact mul_ne_zero hx (h.nonzero hi hj he ha)

/-- Either the two nonzero orientations give a new edge, or the
exterior witness forces the row on the old tree to be zero. -/
theorem exterior (h : Tests s a C b R) (hi : s i = true) (hj : s j = true)
    (hij : i ≠ j) (he : Exterior C R i j) :
    row a i = 0 ∨ (orient C b i j ≠ 0 ∧ orient C b j i ≠ 0) := by
  by_cases ha : row a i = 0
  · exact Or.inl ha
  right
  refine ⟨h.nonzero hi hj he ha,?_⟩
  obtain ⟨x,hx⟩ := h.kernel_row hj
  have e := (h.main.pair i j hij hi hj).ij
  rw [mixed,hit_scale hx] at e
  intro hz
  rw [hz,mul_zero,add_zero] at e
  exact h.hit_ne hi hj he ha e

/-- Given the same main input in the two blocks, a probe parallel
at one end must have the identical multiplier at the other end. -/
theorem common (h : Tests s a C b R) (hi : s i = true) (hj : s j = true)
    (hij : i ≠ j) (he : Exterior C R i j) (ha : row a i ≠ 0)
    (c : H) {x : K} (hx : col (R c) i = x • col b i) :
    col (R c) j = x • col b j := by
  obtain ⟨y,hy⟩ := h.column hj (h.propagate hi hj he ha) c
  have e := ((h.probes c).pair i j hij hi hj).ij
  have e' := (h.main.pair i j hij hi hj).ij
  rw [mixed] at e'
  rw [mixed,hit_column _ _ _ hy,hit_column _ _ _ hx,
    eq_neg_of_add_eq_zero_right e',mul_neg,← sub_eq_add_neg,sub_eq_zero] at e
  rw [hy,mul_right_cancel₀ (h.hit_ne hi hj he ha) e]

end Tests
end Rank2.Forest
