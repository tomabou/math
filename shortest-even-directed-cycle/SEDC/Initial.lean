import SEDC.Frame
import SEDC.ComputeDegree
import WeightedEdmonds.Local.Initialization

/-!
# Recovering the initial orders by sparse numerical probes

A frame stores the marked matrix and the inverse of the full matrix.
The second matrix must be invertible when we read an order. We keep
this requirement separate from the bounded degree regularity guards.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Initial
open MvPolynomial WScaling.Polynomial WScaling.Interface
open WSlope WSlope.Global WSlope.Param
open WSlope.Param.Init (LineProbe onLine)

variable {n s : ℕ} {k ι : Type}

def pair (B R : Square n k) : Labels n → k :=
  appendFun (WScaling.Polynomial.pack B) (WScaling.Polynomial.pack R)

@[simp] theorem X_pair (B R : Square n k) : Xmat n (pair B R) = B := by
  refine Matrix.ext fun i j => ?_
  simp only [Xmat_apply, pair, xIdx, appendFun, Fin.addCases_left,
    WScaling.Polynomial.pack, Equiv.symm_apply_apply]

@[simp] theorem Y_pair (B R : Square n k) : Ymat n (pair B R) = R := by
  refine Matrix.ext fun i j => ?_
  simp only [Ymat_apply, pair, yIdx, appendFun, Fin.addCases_right,
    WScaling.Polynomial.pack, Equiv.symm_apply_apply]

variable [Field k]

def base (n : ℕ) (k : Type) [Field k] : Labels n → k :=
  pair (0 : Square n k) 1

def detGuard (n : ℕ) (k : Type) [Field k] : MvPolynomial (Labels n) k :=
  (Ymat n (MvPolynomial.X (R := k))).det

theorem detGuard_at (u : Labels n → k) : eval u (detGuard n k) = (Ymat n u).det := by
  have he : (eval u).mapMatrix (Ymat n MvPolynomial.X) = Ymat n u :=
    Matrix.ext fun i j => eval_X (f := u) (yIdx i j)
  rw [detGuard, RingHom.map_det, he]

theorem detGuard_base (n : ℕ) (k : Type) [Field k] :
    eval (base n k) (detGuard n k) ≠ 0 := by
  rw [detGuard_at, base, Y_pair, Matrix.det_one]
  exact one_ne_zero

theorem detGuard_degree (n : ℕ) (k : Type) [Field k] :
    (detGuard n k).totalDegree ≤ n := by
  unfold detGuard
  apply DegreeOne.det
  intro i j
  simp

/-- Convert an invertible frame to a center in the original coordinates. -/
def restore (u : Labels n → k) : Labels n → k :=
  pair (Xmat n u) ((Ymat n u)⁻¹ - Xmat n u)

@[simp] theorem restore_X (u : Labels n → k) : Xmat n (restore u) = Xmat n u :=
  X_pair _ _

theorem restore_sum (u : Labels n → k) :
    Xmat n (restore u) + Ymat n (restore u) = (Ymat n u)⁻¹ := by
  rw [restore, X_pair, Y_pair, add_comm (Xmat n u), sub_add_cancel]

theorem restore_unit {u : Labels n → k} (hu : (Ymat n u).det ≠ 0) :
    (Xmat n (restore u) + Ymat n (restore u)) * Ymat n u = 1 := by
  rw [restore_sum]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu)

theorem restore_nonzero {u : Labels n → k} (hu : (Ymat n u).det ≠ 0) :
    (Xmat n (restore u) + Ymat n (restore u)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (restore_unit hu)

variable {sys : System s 4 ι k} {ord : ι → ℕ} {e : Block s (Labels n)} {c : Labels n → k}

section CharacteristicTwo
variable [CharP k 2]

theorem moved_start (u : Labels n → k) :
    moved (Frame.start (0 : Labels n → k)) u = Frame.start u := by
  have hd (i : Labels n) : degreeOf i (F n k) ≤ 4 :=
    (F_degree n k i).trans (by decide : 2 ≤ 4)
  unfold Frame.start
  rw [moved_coefficients _ _ _ (current_degree hd _ _ _), add_zero]

theorem regular_exists (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (hc : (Xmat n c + Ymat n c).det ≠ 0)
    (h : CertifiedAt sys (Frame.start c) e ord) :
    ∃ u, Regular sys ord (Frame.frameSlice e u) := by
  let u := pair (Xmat n c) (Xmat n c + Ymat n c)⁻¹
  have hB : Xmat n c = Xmat n u := (X_pair _ _).symm
  have hR : (Xmat n c + Ymat n c) * Ymat n u = 1 := by
    rw [show u = pair _ _ from rfl, Y_pair]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc)
  have hr := regular_of_certified h
  rw [Frame.slice e c u hB hR] at hr
  exact ⟨u, (regular_iff ht (pow_ne_zero 2 hc)).mp hr⟩

theorem frame_lower (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (h : CertifiedAt sys (Frame.start c) e ord)
    {u : Labels n → k} (hu : (Ymat n u).det ≠ 0) :
    LowerAt (Frame.frameSlice e u) sys.tests ord := by
  rw [← moved_start] at h
  have hh := h.lower.moved (-c)
  rw [moved_compose, neg_add_cancel, moved_zero] at hh
  have hl := WSlope.Param.Init.center_lower (sys := sys) hh (restore u)
  rw [moved_start, Frame.slice e (restore u) u (restore_X _) (restore_unit hu)] at hl
  exact WSlope.Param.Init.lower_unscale ht (pow_ne_zero 2 (restore_nonzero hu)) hl

theorem frame_certified (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (h : CertifiedAt sys (Frame.start c) e ord)
    {u : Labels n → k} (hu : (Ymat n u).det ≠ 0)
    (hr : Regular sys ord (Frame.frameSlice e u)) :
    CertifiedAt sys (Frame.start (restore u)) e ord := by
  rw [← moved_start] at h ⊢
  apply certified_of_regular h
  rw [moved_start, Frame.slice e (restore u) u (restore_X _) (restore_unit hu)]
  exact hr.scale ht (pow_ne_zero 2 (restore_nonzero hu))

end CharacteristicTwo

variable [Fintype ι] {G : Finset k}

def guardSize (sys : System s 4 ι k) := guardCost (6*(2+2*s)) sys

theorem witness_regular [CharP k 2] (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (hc : (Xmat n c + Ymat n c).det ≠ 0)
    (h : CertifiedAt sys (Frame.start c) e ord)
    (hg : n + guardSize sys < G.card) :
    ∃ z : LineProbe (n*n+n*n) (guardSize sys) G,
      (Ymat n (onLine (base n k) z)).det ≠ 0 ∧
      Regular sys ord (Frame.frameSlice e (onLine (base n k) z)) := by
  obtain ⟨z,hz,hr⟩ := WSlope.Param.Init.line_witness (detGuard_base n k)
    (Frame.frame_guard e sys ord) (regular_exists ht hc h)
    ((Nat.add_le_add_right (detGuard_degree n k) (guardSize sys)).trans_lt hg)
  rw [detGuard_at] at hz
  exact ⟨z,hz,hr⟩

variable [DecidableEq k]

/-- A line probe is accepted only if it can be realized by a genuine
center. This filters out singular witnesses before testing an order. -/
def visible (G : Finset k) (sys : System s 4 ι k)
    (e : Block s (Labels n)) (i : ι) (j : ℕ) : Bool :=
  decide (∃ z : LineProbe (n*n+n*n) (guardSize sys) G,
    (Ymat n (onLine (base n k) z)).det ≠ 0 ∧
    occupied (Frame.frameSlice e (onLine (base n k) z)) sys.tests sys.peers i j = true)

def order (G : Finset k) (sys : System s 4 ι k) (e : Block s (Labels n)) (i : ι) : ℕ :=
  ((List.range (sys.bound+1)).find? (visible G sys e i)).getD (sys.bound+1)

variable [CharP k 2]

theorem visible_at (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (hc : (Xmat n c + Ymat n c).det ≠ 0)
    (h : CertifiedAt sys (Frame.start c) e ord)
    (hg : n + guardSize sys < G.card) (i : ι) :
    visible G sys e i (ord i) = true := by
  obtain ⟨z,hz,hr⟩ := witness_regular ht hc h hg
  obtain ⟨j,hj,hn⟩ := hr.attained i
  apply decide_eq_true
  refine ⟨z,hz,List.any_eq_true.mpr ⟨j,hj,decide_eq_true ?_⟩⟩
  rw [← h.common i j hj]
  exact hn

theorem before_order (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (h : CertifiedAt sys (Frame.start c) e ord)
    (i : ι) (j : ℕ) (hj : j < ord i) :
    visible G sys e i j ≠ true := by
  intro hh
  unfold visible at hh
  obtain ⟨z,hz,hv⟩ := of_decide_eq_true hh
  obtain ⟨a,ha,hn⟩ := List.any_eq_true.mp hv
  have hl := frame_lower ht h hz
  exact (of_decide_eq_true hn) (hl a j (by rwa [h.common i a ha]))

/-- The first occupied order is the certified order. A sparse probe
attains it and every accepted probe respects the universal lower bound. -/
theorem order_eq (ht : ∀ i, ∃ a, Equivariant (sys.tests i) a)
    (hc : (Xmat n c + Ymat n c).det ≠ 0)
    (h : CertifiedAt sys (Frame.start c) e ord)
    (hb : ∃ B : ℕ, B * 1 ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B)
    (hg : n + guardSize sys < G.card) :
    order G sys e = ord := by
  funext i
  unfold order
  rw [first_true (WSlope.Param.Init.order_limit h hb i) (visible_at ht hc h hg i)
    (before_order ht h i)]
  rfl

end SEDC.Initial

end
