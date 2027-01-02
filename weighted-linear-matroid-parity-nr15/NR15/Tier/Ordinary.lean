import NR15.Tier.Response
import NR15.Tier.Gather

/-!
O1.  Tag each column of the ordinary instance either by a unit row or
by an original white axis.  Distinct columns may have the same tag. The
projection sums the copies of a white axis.  For distinct tags the
unit columns can all be eliminated at once.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Ordinary
open Matrix Finset Set Sum

variable {F R W K : Type} [Field F] [Fintype R] [Fintype W] [Fintype K]
  [DecidableEq R] [DecidableEq W]
  {A : Matrix R W F} {tag : K → R ⊕ W}

def data (A : Matrix R W F) (tag : K → R ⊕ W) : Matrix R K F :=
  Matrix.of fun i k => Sum.elim (Pi.single i 1 : R → F) (A i) (tag k)

def project (F : Type) [Field F] (tag : K → R ⊕ W) :
    (R ⊕ K → F) →ₗ[F] R ⊕ W → F where
  toFun z := Sum.elim (z ∘ inl) ((gather F tag (z ∘ inr)) ∘ inr)
  map_add' x y := by
    have e : (x + y) ∘ inr = (x ∘ inr : K → F) + y ∘ inr := rfl
    ext i
    cases i <;> simp [e]
  map_smul' t x := by
    have e : (t • x) ∘ inr = t • (x ∘ inr : K → F) := rfl
    ext i
    cases i <;> simp [e]

def fill (A : Matrix R W F) (x : R ⊕ W → F) : R ⊕ W → F :=
  Sum.elim (-(A *ᵥ (x ∘ inr))) (x ∘ inr)

def lift (A : Matrix R W F) (tag : K → R ⊕ W) :
    (R ⊕ W → F) →ₗ[F] R ⊕ K → F where
  toFun x := Sum.elim (x ∘ inl) (fill A x ∘ tag)
  map_add' x y := by
    have e : (x + y) ∘ inr = (x ∘ inr : W → F) + y ∘ inr := rfl
    ext i
    cases i with
    | inl i => rfl
    | inr k => cases h : tag k <;> simp [fill, h, e, mulVec_add, add_comm]
  map_smul' t x := by
    have e : (t • x) ∘ inr = t • (x ∘ inr : W → F) := rfl
    ext i
    cases i with
    | inl i => rfl
    | inr k => cases h : tag k <;> simp [fill, h, e, mulVec_smul]

/-- The principal nullspace with the unused coordinates zero-extended.
A row remains active precisely when its unit tag is absent. -/
def active (A : Matrix R W F) (tag : K → R ⊕ W) (x : R ⊕ W → F) : Prop :=
  (∀ j, j ∉ Set.range tag → fill A x j = 0) ∧
  ∀ k, Sum.elim (x ∘ inl) (Aᵀ *ᵥ (x ∘ inl)) (tag k) = 0

theorem row (A : Matrix R W F) (tag : K → R ⊕ W) (v : K → F) (i : R) :
    (data A tag *ᵥ v) i =
      gather F tag v (inl i) + (A *ᵥ ((gather F tag v) ∘ inr)) i := by
  let b := gather F tag v
  have e : b = Sum.elim (b ∘ inl) (b ∘ inr) := by ext j; cases j <;> rfl
  change (Sum.elim (Pi.single i 1 : R → F) (A i) ∘ tag) ⬝ᵥ v = _
  rw [← dot_gather]
  change Sum.elim (Pi.single i 1 : R → F) (A i) ⬝ᵥ b = _
  conv => lhs; rhs; rw [e]
  rw [sumElim_dotProduct_sumElim, single_dotProduct, one_mul]
  rfl

omit [Fintype W] [Fintype K] [DecidableEq W] in
theorem col (A : Matrix R W F) (tag : K → R ⊕ W) (u : R → F) (k : K) :
    ((data A tag)ᵀ *ᵥ u) k = Sum.elim u (Aᵀ *ᵥ u) (tag k) := by
  cases e : tag k with
  | inl i =>
    have v : (data A tag)ᵀ k = (Pi.single i 1 : R → F) := by
      ext j
      by_cases h : i = j
      · subst j; simp [data, e]
      · simp [data, e, h, Ne.symm h]
    change (data A tag)ᵀ k ⬝ᵥ u = _
    rw [v, single_dotProduct, one_mul]
    rfl
  | inr j =>
    have v : (data A tag)ᵀ k = Aᵀ j := by ext i; simp [data, e]
    change (data A tag)ᵀ k ⬝ᵥ u = _
    rw [v]
    rfl

theorem kernel (A : Matrix R W F) (tag : K → R ⊕ W) (z : R ⊕ K → F) :
    nullspace (bipartite (data A tag)) z ↔
    gather F tag (z ∘ inr) = fill A (project F tag z) ∧
    ∀ k, Sum.elim (z ∘ inl) (Aᵀ *ᵥ (z ∘ inl)) (tag k) = 0 := by
  rw [nullspace, bipartite_iff]
  constructor
  · rintro ⟨l, r⟩
    constructor
    · ext j
      cases j with
      | inl i =>
        have e := congrFun l i
        rw [row] at e
        exact eq_neg_of_add_eq_zero_left e
      | inr w => rfl
    · intro k
      exact (col _ _ _ _).symm.trans (congrFun r k)
  · rintro ⟨l, r⟩
    constructor
    · ext i
      rw [row]
      exact eq_neg_iff_add_eq_zero.mp (congrFun l (inl i))
    · ext k
      rw [col]
      exact r k

theorem lift_gather {x : R ⊕ W → F} (inj : Function.Injective tag)
    (h : active A tag x) : gather F tag ((lift A tag x) ∘ inr) = fill A x :=
  gather_pull inj _ h.1

theorem right {x : R ⊕ W → F} (inj : Function.Injective tag)
    (h : active A tag x) : project F tag (lift A tag x) = x := by
  ext i
  cases i with
  | inl i => rfl
  | inr j => exact congrFun (lift_gather inj h) (inr j)

theorem eliminate (A : Matrix R W F) (inj : Function.Injective tag) :
    OnKernel (nullspace (bipartite (data A tag))) (active A tag)
      (project F tag) (lift A tag) := by
  constructor
  · intro z hz
    obtain ⟨l,r⟩ := (kernel _ _ _).mp hz
    refine ⟨?_, r⟩
    intro i hi
    rw [← l, gather_miss hi]
  · intro x hx
    rw [kernel, right inj hx]
    exact ⟨lift_gather inj hx, hx.2⟩
  · intro z hz
    have l := ((kernel _ _ _).mp hz).1
    ext i
    cases i with
    | inl i => rfl
    | inr k =>
      change fill A (project F tag z) (tag k) = _
      rw [← l, gather_tag inj]
      rfl
  · exact fun _ h => right inj h

theorem project_response {z : R ⊕ K → F} (inj : Function.Injective tag)
    (h : Response F (nullspace (bipartite (data A tag))) z) :
    Response F (active A tag) (project F tag z) :=
  (eliminate A inj).transport h


theorem duplicate {z : R ⊕ K → F} (non : ¬Function.Injective tag)
    (h : Response F (nullspace (bipartite (data A tag))) z) :
    project F tag z = 0 := by
  classical
  obtain ⟨i,j,e,ne⟩ : ∃ i j, tag i = tag j ∧ i ≠ j := by
    by_contra! a
    exact non (fun _ _ h => a _ _ h)
  let v : K → F := Pi.single i 1 - Pi.single j 1
  let x : R ⊕ K → F := Sum.elim 0 v
  have gx : gather F tag (x ∘ inr) = 0 := by
    change gather F tag v = _
    unfold v
    rw [map_sub, gather_single, gather_single, e, sub_self]
  have px : project F tag x = 0 := by
    ext u
    cases u with
    | inl r => rfl
    | inr w => exact congrFun gx (inr w)
  apply h.vanish (project F tag) _ _ px
  · intro eq
    have f : v i = 0 := congrFun eq (inr i)
    simp [v, ne] at f
  · rw [kernel, px, gx]
    have x0 : x ∘ inl = (0 : R → F) := rfl
    constructor
    · ext u
      cases u <;> simp [fill, Function.comp_def, mulVec, dotProduct]
    · intro k
      rw [x0, mulVec_zero]
      cases tag k <;> rfl

omit [Fintype W] in
theorem missing {z : R ⊕ K → F} {i : R}
    (zero : ∀ j, A i j = 0) (miss : inl i ∉ Set.range tag)
    (h : Response F (nullspace (bipartite (data A tag))) z)
    {N : Type} [AddCommGroup N] [Module F N] (out : (R ⊕ W → F) →ₗ[F] N)
    (kill : out (Pi.single (inl i) 1) = 0) :
    out (project F tag z) = 0 := by
  let v : R → F := Pi.single i 1
  let x : R ⊕ K → F := Sum.elim v 0
  have px : project F tag x = Pi.single (inl i) 1 := by
    have gx : gather F tag (x ∘ inr) = 0 := map_zero _
    ext u
    cases u with
    | inl r => change v r = _; simp [v, Pi.single_apply]
    | inr w =>
      change gather F tag (x ∘ inr) (inr w) = _
      simp [gx]
  apply h.vanish (out.comp (project F tag)) (z := x)
  · intro eq
    have f : v i = 0 := congrFun eq (inl i)
    simp [v] at f
  · rw [nullspace, bipartite_iff]
    refine ⟨mulVec_zero _, ?_⟩
    ext k
    change (data A tag)ᵀ k ⬝ᵥ (Pi.single i 1 : R → F) = 0
    rw [dotProduct_single, mul_one, transpose_apply]
    change Sum.elim (Pi.single i 1 : R → F) (A i) (tag k) = 0
    cases e : tag k with
    | inl r =>
      have ne : r ≠ i := fun t => miss ⟨k, e.trans (congrArg inl t)⟩
      simp [ne]
    | inr w => exact zero w
  · rw [LinearMap.comp_apply, px, kill]

end NR15.Tier.Ordinary
