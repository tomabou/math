import BDProfile
import OIRanks
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Matrix profiles on ordered arrays

Any family of polynomial matrices with tensor-coordinate rows gives a
profile. Enlarge the full matrix by all columns of all proper restrictions,
padded by zero. This makes the extension law automatic. If Done holds,
every original column belongs to the span of the padded proper columns.
This construction does not require an identity for the input matrices.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OI
variable {d h n m k : ℕ} {F : Type*} [Field F]

theorem reword_trans (u : Fin k ↪o Fin m) (f : Fin m ↪o Fin n)
    (p : Slots d h k) : reword (u.trans f) p = reword f (reword u p) := by
  funext t
  change move (u.trans f) (p t) = move f (move u (p t))
  rcases p t with _ | ⟨⟨i,a⟩,⟨j,b⟩⟩ <;> rfl

theorem Padded.factor {u : Fin k ↪o Fin m} {f : Fin m ↪o Fin n}
    {x : Slots d h k → F} {y : Slots d h m → F} {z : Slots d h n → F}
    (hy : Padded u x y) (hz : Padded (u.trans f) x z) : Padded f y z := by
  constructor
  · intro p
    by_cases he : p ∈ Set.range (reword u)
    · obtain ⟨a,rfl⟩ := he
      rw [← reword_trans, hz.1, hy.1]
    · rw [hy.2 p he]
      apply hz.2
      rintro ⟨a,ha⟩
      rw [reword_trans] at ha
      exact he ⟨a,reword_injective f ha⟩
  · intro p he
    apply hz.2
    rintro ⟨a,ha⟩
    rw [reword_trans] at ha
    exact he ⟨_,ha⟩

end OI

namespace BoundedRank
open OI

variable {d h m n k : ℕ} {K : Type} [Field K]

section Tests

variable {I L : Type} [Fintype I] [Fintype L]

/-- All possible nonzero minor tests, allowing repeated indices. -/
def coefficientTests (M : Matrix I L (Poly d n)) : Finset (Poly d n) :=
  (Finset.range (Fintype.card L + 1)).biUnion fun b =>
    (Finset.univ : Finset ((Fin b → I) × (Fin b → L))).image fun p =>
      (M.submatrix p.1 p.2).det

theorem sameCoefficients {M : Matrix I L (Poly d n)} {A B : Data d n K}
    (tests : ∀ p ∈ coefficientTests M, onData A p ≠ 0 ↔ onData B p ≠ 0) :
    SameMinors (M.map (onData A)) (M.map (onData B)) := by
  intro b hb u v
  have mem : (M.submatrix u v).det ∈ coefficientTests M := by
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_range.mpr (Nat.lt_succ_of_le hb),
      Finset.mem_image.mpr ⟨(u,v),Finset.mem_univ _,rfl⟩⟩
  have e := tests _ mem
  rw [RingHom.map_det, RingHom.map_det] at e
  exact e

end Tests

abbrev CoeffFamily (d : ℕ) (J : ℕ → ℕ → Type) :=
  ∀ h n, Matrix (Slots d h n) (J h n) (Poly d n)

abbrev SmallColumns (J : ℕ → ℕ → Type) (h n : ℕ) :=
  Σ k : Fin n, Inc k.val n × J h k.val

variable {J : ℕ → ℕ → Type} [∀ h n, Fintype (J h n)]

/-- The entries of every strict restriction, embedded into the larger
coordinate set by increasing substitution and zero padding. -/
def smallerMatrix (M : CoeffFamily d J) (h n : ℕ) :
    Matrix (Slots d h n) (SmallColumns J h n) (Poly d n) :=
  Matrix.of fun q c =>
    Function.extend (reword c.2.1)
      (fun p => reindex c.2.1 (M h c.1.val p c.2.2)) (fun _ => 0) q

def largerMatrix (M : CoeffFamily d J) (h n : ℕ) :
    Matrix (Slots d h n) (J h n ⊕ SmallColumns J h n) (Poly d n) :=
  Matrix.of fun q c => Sum.elim (M h n q) (smallerMatrix M h n q) c

omit [∀ h n, Fintype (J h n)] in
theorem smallerPadded (M : CoeffFamily d J) (A : Data d n K)
    (lt : k < n) (f : Inc k n) (a : J h k) :
    Padded f (((M h k).map (onData (pull A f))).col a)
      (((smallerMatrix M h n).map (onData A)).col ⟨⟨k,lt⟩,f,a⟩) := by
  constructor
  · intro p
    change onData A (Function.extend (reword f) (fun x => reindex f (M h k x a))
        (fun _ => 0) (reword f p)) = onData (pull A f) (M h k p a)
    rw [(reword_injective f).extend_apply, onData_reindex]
  · intro p hp
    change onData A (Function.extend (reword f) (fun x => reindex f (M h k x a))
        (fun _ => 0) p) = 0
    rw [Function.extend_apply' _ _ _ hp, map_zero]

def smallerSpace (M : CoeffFamily d J) (h : ℕ) (A : Data d n K) :
    Submodule K (Slots d h n → K) :=
  LinearMap.range ((smallerMatrix M h n).map (onData A)).mulVecLin

def largerSpace (M : CoeffFamily d J) (h : ℕ) (A : Data d n K) :
    Submodule K (Slots d h n → K) :=
  LinearMap.range ((largerMatrix M h n).map (onData A)).mulVecLin

theorem smallerColumn (M : CoeffFamily d J) (A : Data d n K)
    (c : SmallColumns J h n) :
    ((smallerMatrix M h n).map (onData A)).col c ∈ smallerSpace M h A := by
  rw [smallerSpace,Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨c,rfl⟩

theorem subsetLarger (M : CoeffFamily d J) (h : ℕ) (A : Data d n K) :
    smallerSpace M h A ≤ largerSpace M h A := by
  rw [smallerSpace,largerSpace,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  exact Submodule.subset_span ⟨Sum.inr c,rfl⟩

theorem originalLarger (M : CoeffFamily d J) (A : Data d n K) (a : J h n) :
    ((M h n).map (onData A)).col a ∈ largerSpace M h A := by
  rw [largerSpace,Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨Sum.inl a,rfl⟩

theorem smallerIncludes (M : CoeffFamily d J) (h : ℕ) {k n : ℕ} (lt : k < n)
    (A : Data d n K) (f : Inc k n) :
    ∀ v ∈ largerSpace M h (pull A f), ∃ w ∈ smallerSpace M h A, Padded f v w := by
  rw [largerSpace,Matrix.range_mulVecLin]
  apply pad_span
  rintro _ ⟨c,rfl⟩
  rcases c with a | ⟨j,u,a⟩
  · exact ⟨_,smallerColumn M A ⟨⟨k,lt⟩,f,a⟩,smallerPadded M A lt f a⟩
  · have hi : j.val < n := j.isLt.trans lt
    refine ⟨_,smallerColumn M A ⟨⟨j.val,hi⟩,u.trans f,a⟩,?_⟩
    apply Padded.factor (smallerPadded M (pull A f) j.isLt u a)
    exact smallerPadded M A hi (u.trans f) a

/-- A concrete realization of the application-independent profile structure. -/
def matrixProfile (M : CoeffFamily d J) : Profile d where
  full := fun h _ {_} [_] A => HasPivot (largerSpace M h A)
  part := fun h _ {_} [_] A => HasPivot (smallerSpace M h A)
  tests := fun h n => coefficientTests (largerMatrix M h n) ∪
    coefficientTests (smallerMatrix M h n)
  agree := by
    intro h n K _ _ A B eq
    constructor
    · intro p
      apply SameMinors.pivot
      apply sameCoefficients
      exact fun q hq => eq q (Finset.mem_union_left _ hq)
    · intro p
      apply SameMinors.pivot
      apply sameCoefficients
      exact fun q hq => eq q (Finset.mem_union_right _ hq)
  extend := by
    intro h k n lt K _ _ A f p hp
    exact hp.padded f (smallerIncludes M h lt A f)

theorem matrixDone_eq (M : CoeffFamily d J) (A : Data d n K)
    (ok : Done (matrixProfile M) h A) : smallerSpace M h A = largerSpace M h A :=
  eq_of_pivots (subsetLarger M h A) ok

theorem matrixDone_mem (M : CoeffFamily d J) (A : Data d n K)
    (ok : Done (matrixProfile M) h A) (a : J h n) :
    ((M h n).map (onData A)).col a ∈ smallerSpace M h A := by
  rw [matrixDone_eq M A ok]
  exact originalLarger M A a

/-- Zero padding on all tensor slots along a common vertex injection. -/
def padding (f : Inc k n) : (Slots d h k → K) →ₗ[K] (Slots d h n → K) where
  toFun v := Function.extend (reword f) v 0
  map_add' x y := by
    funext p
    by_cases hp : p ∈ Set.range (reword f)
    · obtain ⟨q,rfl⟩ := hp
      simp only [Pi.add_apply,(reword_injective f).extend_apply]
    · simp only [Pi.add_apply,Function.extend_apply' _ _ _ hp,Pi.zero_apply,add_zero]
  map_smul' a x := by
    funext p
    by_cases hp : p ∈ Set.range (reword f)
    · obtain ⟨q,rfl⟩ := hp
      simp only [Pi.smul_apply,(reword_injective f).extend_apply,RingHom.id_apply]
    · simp only [Pi.smul_apply,Function.extend_apply' _ _ _ hp,Pi.zero_apply,smul_zero]

theorem padding_spec (f : Inc k n) (v : Slots d h k → K) :
    Padded f v (padding f v) :=
  ⟨fun p => (reword_injective f).extend_apply _ _ p,
   fun q hq => Function.extend_apply' _ _ q hq⟩

theorem padding_unique {f : Inc k n} {v : Slots d h k → K} {w : Slots d h n → K}
    (pad : Padded f v w) : w = padding f v := by
  funext p
  by_cases hp : p ∈ Set.range (reword f)
  · obtain ⟨q,rfl⟩ := hp
    exact (pad.1 q).trans ((padding_spec f v).1 q).symm
  · exact (pad.2 p hp).trans ((padding_spec f v).2 p hp).symm

/-- If a functional vanishes on the padded columns from all smaller
arrays, it also vanishes on every column of the input array. -/
theorem matrixDone (M : CoeffFamily d J) (A : Data d n K)
    (ok : Done (matrixProfile M) h A) (L : (Slots d h n → K) →ₗ[K] K)
    (vanish : ∀ k, k < n → ∀ (f : Inc k n) (j : J h k),
      L (padding f (fun p => onData (pull A f) (M h k p j))) = 0)
    (a : J h n) : L (fun p => onData A (M h n p a)) = 0 := by
  have inc : smallerSpace M h A ≤ LinearMap.ker L := by
    rw [smallerSpace, Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,f,b⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    rw [padding_unique (smallerPadded M A j.isLt f b)]
    exact vanish j.val j.isLt f b
  exact LinearMap.mem_ker.mp (inc (matrixDone_mem M A ok a))

/-- A nonzero evaluation of one full column therefore occurs on a padded
column of a strict restriction. -/
theorem matrixEscape (M : CoeffFamily d J) (A : Data d n K)
    (ok : Done (matrixProfile M) h A) (L : (Slots d h n → K) →ₗ[K] K)
    (a : J h n) (ne : L (fun p => onData A (M h n p a)) ≠ 0) :
    ∃ k, k < n ∧ ∃ (f : Inc k n) (j : J h k),
      L (padding f (fun p => onData (pull A f) (M h k p j))) ≠ 0 := by
  by_contra bad
  apply ne
  apply matrixDone M A ok L _ a
  intro k hk f j
  exact by_contra fun e => bad ⟨k,hk,f,j,e⟩

end BoundedRank
