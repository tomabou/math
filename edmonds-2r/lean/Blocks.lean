import Local
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Two-dimensional block identities for scalar transfers

The main statements here begin with normalized blocks, low-order
word tests and regular fixed points. No characteristic restriction is used.
-/
set_option autoImplicit false
namespace SymbolicRank
variable {F : Type*} [Field F]

def f (F : Type*) [Field F] : V F := (0, 1)

theorem smulFirst (x : F) (v : V F) : (x • v).1 = x • v.1 := rfl
theorem smulSecond (x : F) (v : V F) : (x • v).2 = x • v.2 := rfl

theorem coordinates (v : V F) : v = v.1 • e F + v.2 • f F := by
  apply Prod.ext <;> simp [e, f, smul_eq_mul]

theorem image (A : Block F) (v : V F) :
    A v = v.1 • A (e F) + v.2 • A (f F) := by
  conv_lhs => rw [coordinates v]
  rw [map_add, map_smul, map_smul]

theorem projSnd (A : Block F) (v : V F) (h : (A (e F)).2 = 0) :
    (A v).2 = (A (f F)).2 * v.2 := by
  rw [image A v]
  simp [h, smul_eq_mul, mul_comm]

theorem upper (A : Block F) (h : (A (e F)).2 = 0) :
    A (e F) = (A (e F)).1 • e F := by
  apply Prod.ext <;> simp [e, smul_eq_mul] at h ⊢
  exact h

/-- A nonzero linear functional killing two vectors forces dependence. -/
theorem dependent (a : V F →ₗ[F] F) (u v : V F) (hne : a ≠ 0)
    (hu : a u = 0) (hv : a v = 0) : bracket u v = 0 := by
  have co (x : V F) : a x = x.1 * a (e F) + x.2 * a (f F) := by
    conv_lhs => rw [coordinates x]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [co] at hu hv
  by_cases ha : a (e F) = 0
  · have hb : a (f F) ≠ 0 := by
      intro z
      apply hne
      apply LinearMap.ext
      intro x
      rw [co, ha, z]
      simp
    apply mul_left_cancel₀ hb
    unfold bracket
    linear_combination u.1 * hv - v.1 * hu
  · apply mul_left_cancel₀ ha
    unfold bracket
    linear_combination v.2 * hu - u.2 * hv

/-- Matrix adjugacy, characterized by the area pairing. -/
def Paired (A B : Block F) : Prop :=
  ∀ v w, bracket v (A w) + bracket w (B v) = 0

/-- The quadratic, cubic and quartic alternating words of a two-block
restriction. Zero diagonal blocks exclude all other words at these orders. -/
def WordTests (A B : Block F) : Prop :=
    (A (e F)).2 + (B (e F)).2 = 0 ∧
    (A (B (e F))).2 = 0 ∧
    (B (A (e F))).2 = 0 ∧
    (A (B (A (e F)))).2 + (B (A (B (e F)))).2 = 0

theorem edgeCoordinates (A B : Block F)
    (test : WordTests A B) (h : (A (e F)).2 ≠ 0) :
    (B (e F)).1 = (A (f F)).2 ∧ (B (e F)).2 = -(A (e F)).2 ∧
    (B (f F)).1 = -(A (f F)).1 ∧ (B (f F)).2 = (A (e F)).1 := by
  obtain ⟨quadratic, left, right, quartic⟩ := test
  have hb : (B (e F)).2 = -(A (e F)).2 := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact quadratic)
  rw [image A (B (e F))] at left
  rw [image B (A (e F))] at right
  simp only [Prod.snd_add, smulSecond, smul_eq_mul, hb] at left right
  have hr : (B (e F)).1 = (A (f F)).2 := by
    apply mul_left_cancel₀ h
    linear_combination left
  have hw : (B (f F)).2 = (A (e F)).1 := by
    apply mul_left_cancel₀ h
    linear_combination right
  refine ⟨hr, hb, ?_, hw⟩
  rw [image A (B (A (e F))), image B (A (B (e F))),
      image A (B (e F)), image B (A (e F))] at quartic
  simp only [Prod.fst_add, smulFirst, Prod.snd_add, smulSecond,
             smul_eq_mul, hr, hw, hb] at quartic
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  linear_combination quartic

theorem wordPair (A B : Block F)
    (test : WordTests A B) (h : (A (e F)).2 ≠ 0) :
    Paired A B := by
  obtain ⟨hr, hb, hs, hw⟩ := edgeCoordinates A B test h
  intro v w
  rw [image A w, image B v]
  simp only [bracket, Prod.fst_add, smulFirst, Prod.snd_add, smulSecond,
             smul_eq_mul, hr, hb, hs, hw]
  ring

theorem wordPartner (A B : Block F)
    (test : WordTests A B) (h : (A (e F)).2 ≠ 0) :
    ∃ d : F, A (B (e F)) = d • e F ∧ B (A (e F)) = d • e F := by
  obtain ⟨hr, hb, hs, hw⟩ := edgeCoordinates A B test h
  refine ⟨(A (e F)).1 * (A (f F)).2 - (A (f F)).1 * (A (e F)).2, ?_, ?_⟩
  · rw [image A (B (e F)), hr, hb]
    apply Prod.ext <;> simp [smul_eq_mul, e, f] <;> ring
  · rw [image B (A (e F))]
    apply Prod.ext <;>
      simp only [Prod.fst_add, smulFirst, Prod.snd_add, smulSecond,
             smul_eq_mul, hr, hb, hs, hw] <;>
      simp [e] <;> ring

variable {I : Type*} [Fintype I]

/-- The fixed point for a normalized system v = X (b + Cv). -/
def Solves (C : I → I → Block F) (x : I → F) (v : I → V F) : Prop :=
  ∀ i, v i = x i • (e F + ∑ j, C i j (v j))

theorem balance (C : I → I → Block F) (x : I → F) (v : I → V F)
    (hv : Solves C x v) (i : I) :
    (v i).2 = ∑ j, bracket (v i) (C i j (v j)) := by
  have h : bracket (v i) (e F + ∑ j, C i j (v j)) = 0 := by
    conv_lhs => lhs; rw [hv i]
    simp only [bracket, smulFirst, smulSecond, smul_eq_mul]
    ring
  simp only [bracket, e, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    Finset.mul_sum, Finset.sum_sub_distrib, mul_add, mul_one, zero_add] at h ⊢
  linear_combination -h

/-- Characteristic-free cancellation, including systems with more than
three vertices. The diagonal condition avoids division by two. -/
theorem complete (C : I → I → Block F) (x : I → F) (v : I → V F)
    (hv : Solves C x v) (diag : ∀ i, C i i = 0)
    (tests : ∀ i j, i ≠ j → WordTests (C i j) (C j i))
    (edges : ∀ i j, i ≠ j → (C i j (e F)).2 ≠ 0) :
    ∑ i, (v i).2 = 0 := by
  simp_rw [balance C x v hv]
  rw [← Fintype.sum_prod_type (fun p : I × I => bracket (v p.1) (C p.1 p.2 (v p.2)))]
  apply Finset.sum_involution (fun p _ => Prod.swap p)
  · rintro ⟨i, j⟩ _
    by_cases h : i = j
    · subst j
      simp [diag, bracket]
    · exact wordPair _ _ (tests i j h) (edges i j h) (v i) (v j)
  · rintro ⟨i,j⟩ _ ne eq
    have h : j = i := congrArg Prod.fst eq
    subst j
    simp [diag, bracket] at ne
  · intros; exact Finset.mem_univ _
  · intros; exact Prod.swap_swap _


/-- Regularity in the equivalent form of a trivial homogeneous kernel. -/
def BlockRegular (C : I → I → Block F) (x : I → F) : Prop :=
  ∀ w : I → V F, (∀ i, w i = x i • ∑ j, C i j (w j)) → w = 0

/-- Solutions with the same forcing agree. -/
theorem regularUnique {C : I → I → Block F} {x : I → F}
    (ok : BlockRegular C x) (b u v : I → V F)
    (hu : ∀ i, u i = x i • (b i + ∑ j, C i j (u j)))
    (hv : ∀ i, v i = x i • (b i + ∑ j, C i j (v j))) : u = v := by
  apply sub_eq_zero.mp
  apply ok
  intro i
  simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  conv_lhs => rw [hu i, hv i]
  rw [← smul_sub]
  congr 1
  abel

def scalarSystem (P : I → I → F) (x : I → F) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.pi (fun i =>
    LinearMap.proj i - x i • ∑ j, P i j • LinearMap.proj j)

theorem scalarApply (P : I → I → F) (x z : I → F) (i : I) :
    scalarSystem P x z i = z i - x i * ∑ j, P i j * z j := by
  simp [scalarSystem, LinearMap.sum_apply, smul_eq_mul]

theorem upperLift (C : I → I → Block F) (P : I → I → F)
    (hP : ∀ i j, C i j (e F) = P i j • e F)
    (z : I → F) (i : I) :
    (∑ j, C i j (z j • e F)) = (∑ j, P i j * z j) • e F := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, hP, smul_smul, mul_comm]

/-- On an independent set the first coordinates solve a scalar system. -/
theorem independent {C : I → I → Block F} {x : I → F} {v : I → V F}
    (ok : BlockRegular C x) (sol : Solves C x v)
    (P : I → I → F) (hP : ∀ i j, C i j (e F) = P i j • e F) :
    ∃ s : I → F, (∀ i, s i = x i * (1 + ∑ j, P i j * s j)) ∧
      ∀ i, v i = s i • e F := by
  have inj : Function.Injective (scalarSystem P x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have eq : (fun i => w i • e F) = (0 : I → V F) := by
      apply ok
      intro i
      have hi : w i = x i * ∑ j, P i j * w j := by
        apply sub_eq_zero.mp
        rw [← scalarApply, hw]
        rfl
      rw [upperLift C P hP, smul_smul, ← hi]
    funext i
    simpa [e, smul_eq_mul] using congrArg Prod.fst (congrFun eq i)
  obtain ⟨s, hs⟩ := LinearMap.surjective_of_injective inj x
  have eq (i : I) : s i = x i * (1 + ∑ j, P i j * s j) := by
    have hi := congrFun hs i
    rw [scalarApply] at hi
    linear_combination hi
  refine ⟨s, eq, ?_⟩
  have hv : v = fun i => s i • e F := by
    apply regularUnique ok (fun _ => e F) _ _ sol
    intro i
    rw [upperLift C P hP]
    conv_lhs => rw [eq i]
    module
  exact fun i => congrFun hv i

theorem empty {C : I → I → Block F} {x : I → F} {v : I → V F}
    (ok : BlockRegular C x) (sol : Solves C x v)
    (h : ∀ i j, (C i j (e F)).2 = 0) : ∑ i, (v i).2 = 0 := by
  obtain ⟨s, _, hs⟩ := independent ok sol (fun i j => (C i j (e F)).1)
    (fun i j => upper _ (h i j))
  simp [hs, e, smul_eq_mul]

/-- An axis with an isolated first endpoint forces the second diagonal
entries on the two upper triangular blocks to agree. -/
theorem isolatedAxis (L T A R : Block F) (q : F)
    (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hL : (L (e F)).2 = 0) (hT : (T (e F)).2 = 0)
    (hA : (A (e F)).2 ≠ 0) (test : WordTests A R)
    (axisTest : ∀ t : F, bracket (e F + t • T (e F))
       (L (e F + t • R (e F)) +
            t • T (A (e F + t • R (e F)))) = 0) :
    (T (f F)).2 = (L (f F)).2 := by
  have hR : (R (e F)).2 = -(A (e F)).2 :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact test.1)
  have hAR : (A (R (e F))).2 = 0 := test.2.1
  let z := (T (e F)).1
  let y := (A (e F)).2 * ((T (f F)).2 - (L (f F)).2)
  have p (t : F) : (1 + t * z) * t * y = 0 := by
    have h := axisTest t
    simp only [bracket, Prod.fst_add, Prod.snd_add, smulFirst, smulSecond,
      smul_eq_mul, hT] at h
    rw [projSnd L _ hL, projSnd T _ hT] at h
    simp only [map_add, map_smul, Prod.snd_add, smulSecond,
      smul_eq_mul, hR, hAR] at h
    unfold z y
    simp only [e] at h ⊢
    linear_combination h
  have py : y = 0 := by
    by_contra hy
    have h1 : 1 + z = 0 := by
      simpa using (mul_eq_zero.mp (p 1)).resolve_right hy
    have h2 : 1 + q * z = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (p q)).resolve_right hy)).resolve_right hq
    apply hq1
    linear_combination q * h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp py).resolve_left hA)

/-- In the isolated case the target column has zero second coordinate.
Here b is the input at j after simultaneous elimination, and hj is
a_j^D b_j^D = 0 written using w = R_D C_Dj b. -/
theorem isolatedColumn
    (L : Block F) (T : I → Block F) (b : V F) (w : I → V F)
    (hL : (L (e F)).2 = 0) (hT : ∀ k, (T k (e F)).2 = 0)
    (eq : ∀ k, (T k (f F)).2 = (L (f F)).2)
    (hj : b.2 + ∑ k, (w k).2 = 0) :
    (L b + ∑ k, T k (w k)).2 = 0 := by
  simp only [Prod.snd_add, Prod.snd_sum, projSnd L b hL,
             fun k => projSnd (T k) (w k) (hT k), eq]
  rw [← Finset.mul_sum, ← mul_add, hj, mul_zero]

/-- On any independent set a sum of columns coming through upper
triangular blocks stays on the first coordinate line. -/
theorem firstLine (T : I → Block F) (s : I → F)
    (hT : ∀ k, (T k (e F)).2 = 0) :
    (e F + ∑ k, T k (s k • e F)).2 = 0 := by
  simp only [Prod.snd_add, Prod.snd_sum, map_smul, smulSecond, hT, smul_zero]
  simp [e]

theorem killUpper (a : V F →ₗ[F] F) (u w : V F)
    (hne : u ≠ 0) (hu : u.2 = 0) (hw : w.2 = 0) (ha : a u = 0) :
    a w = 0 := by
  have nz : u.1 ≠ 0 := by
    intro z
    exact hne (Prod.ext z hu)
  have he : a (e F) = 0 := by
    rw [coordinates u, hu, zero_smul, add_zero, map_smul, smul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left nz
  rw [coordinates w, hw, zero_smul, add_zero, map_smul, he, smul_zero]

/-- The algebraic conclusion of Lemma 4 on normalized data.
The hypotheses are word tests, one-vertex axis identities and the
ordinary simultaneous solve with its terminal orthogonalities.
No two-vertex test on the target interaction is assumed. -/
theorem localElimination
    (C : I → I → Block F) (A R T : I → Block F) (L : Block F)
    (x : I → F) (v w : I → V F) (a : V F →ₗ[F] F) (q : F)
    (hq : q ≠ 0) (hq1 : q ≠ 1)
    (ok : BlockRegular C x) (sol : Solves C x v)
    (hw : ∀ k, w k = x k • (A k (e F + ∑ l, R l (v l)) + ∑ l, C k l (w l)))
    (hA : ∀ k, (A k (e F)).2 ≠ 0)
    (kind : (∀ k, (T k (e F)).2 = 0) ∨ (∀ k, (T k (e F)).2 ≠ 0))
    (hL : (L (e F)).2 = 0) (hC : ∀ k l, (C k l (e F)).2 = 0)
    (diag : ∀ k, C k k = 0) (tests : ∀ k, WordTests (A k) (R k))
    (hpair : ∀ k l, k ≠ l → ∀ t : F, bracket (e F + t • A k (e F))
       (C k l (e F + t • A l (e F)) +
            t • A k (R l (e F + t • A l (e F)))) = 0)
    (hend : ∀ k, ∀ t : F, bracket (e F + t • T k (e F))
       (L (e F + t • R k (e F)) +
            t • T k (A k (e F + t • R k (e F)))) = 0)
    (active : e F + ∑ k, T k (v k) ≠ 0)
    (hi : a (e F + ∑ k, T k (v k)) = 0)
    (hj : (e F + ∑ k, R k (v k)).2 + ∑ k, (w k).2 = 0) :
    a (L (e F + ∑ k, R k (v k)) + ∑ k, T k (w k)) = 0 := by
  let P := fun k l => (C k l (e F)).1
  have hP : ∀ k l, C k l (e F) = P k l • e F := fun k l => upper _ (hC k l)
  obtain ⟨s, hs, hv⟩ := independent ok sol P hP
  rcases kind with hT | hT
  · have eq := fun k => isolatedAxis L (T k) (A k) (R k) q hq hq1 hL (hT k)
        (hA k) (tests k) (hend k)
    apply killUpper a _ _ active _ (isolatedColumn L T _ w hL hT eq hj) hi
    simp only [hv]
    exact firstLine T s hT
  · choose d hd using fun k => wordPartner _ _ (tests k) (hA k)
    have solve : ∀ u, response C A R x s u → w = u := by
      intro u h
      simp_rw [hv, map_smul] at hw
      exact regularUnique ok (fun k => A k (e F + ∑ l, s l • R l (e F))) w u hw h
    have diagP : ∀ k, P k k = 0 := fun k => by simp [P, diag]
    have prop := commonNeighbors C A R T L P x s d (L (e F)).1 q
      hq hq1 hA hT (upper _ hL) hP diag diagP
      (fun k => (hd k).1) (fun k => (hd k).2) hpair hend hs w solve
    simp_rw [hv, map_smul] at hi ⊢
    exact annihilate a _ _ _ hi prop

end SymbolicRank
#print axioms SymbolicRank.complete
#print axioms SymbolicRank.empty
#print axioms SymbolicRank.localElimination

