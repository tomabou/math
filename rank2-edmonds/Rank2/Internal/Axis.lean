import Rank2.Internal.Edges
import Rank2.Internal.Fraction

/-! Polynomial representations for a single-coordinate move.
The denominator has degree at most two, each endpoint numerator degree
at most three, and a directed interaction numerator at most nine. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree orient)
open Polynomial

variable {m n : ℕ} {K : Type} [Field K] {s : Support m}
    {T : Tree s} {r i j : Fin m} {x : K}
    {a : Left m K} {b : Right m K} {B S : Mid m K} {u : Fin m → K}

def axis (r : Fin m) (u : Fin m → K) (p : Pol m K) := slice (RingHom.id K) r u p

theorem axis_eval (r : Fin m) (u : Fin m → K) (p : Pol m K) (x : K) :
    eval x (axis r u p) = MvPolynomial.eval (Function.update u r x) p :=
  eval_slice _ _ _ _ _

theorem axis_degree {p : Pol m K} (h : Bdeg r p n) (u : Fin m → K) :
    (axis r u p).natDegree ≤ n := h _ _ _

theorem delta_zero (u : Fin m → K) : deltaPoint (Support.all m) 0 u = u := by
  funext i; simp [deltaPoint,masked,Support.all]

theorem scale_zero : scales (0 : Fin m → K) = 0 := by
  ext i j; simp [scales,Matrix.diagonal_apply]

theorem eval_zero_scale (u : Fin m → K) :
    (scale (variableAt (Support.all m) (0 : Fin m → K))).map (MvPolynomial.eval u) = scales u := by
  rw [scale_eval,delta_zero]

def denominator (B : Mid m K) (r : Fin m) (u : Fin m → K) :=
  axis r u (den B (Support.all m) 0)

theorem den_bound (B : Mid m K) (r : Fin m) (u : Fin m → K) :
    (denominator B r u).natDegree ≤ 2 := axis_degree (den_degree _ _ _ _) _

theorem denominator_eval (B : Mid m K) (r : Fin m) (u : Fin m → K) (x : K) :
    eval x (denominator B r u) = (1-B*scales (Function.update u r x)).det := by
  rw [denominator,axis_eval,den_eval,delta_zero]

theorem den_regular :
    eval x (denominator B r u) ≠ 0 ↔ regular B (scales (Function.update u r x)) := by
  rw [denominator_eval,regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

def scalarPoly (a : Left m K) (B : Mid m K) (b : Right m K)
    (r : Fin m) (u : Fin m → K) := axis r u (polynomial a B b (Support.all m) 0 () ())

theorem scalar_bound : (scalarPoly a B b r u).natDegree ≤ 3 :=
  axis_degree (polynomial_degree _ _ _ _ _ _ _ _) _

theorem scalar_test (hr : regular B (scales (Function.update u r x))) :
    eval x (scalarPoly a B b r u) ≠ 0 ↔ Witness a B b (Function.update u r x) := by
  let y := Function.update u r x
  have hh : Resolves B (scales (deltaPoint (Support.all m) 0 y)) (res B (scales y)) := by
    rw [delta_zero]; exact of_regular hr
  have hd := den_regular.mpr hr
  have he := scalar_eval y hh a b
  have hv : eval x (scalarPoly a B b r u) =
      eval x (denominator B r u) * (a * res B (scales y) * b) () () := by
    rw [scalarPoly,denominator,axis_eval,axis_eval]
    exact congrFun (congrFun he ()) ()
  rw [hv, mul_ne_zero_iff]
  constructor
  · intro h
    exact ⟨hr,fun e => h.2 (congrFun (congrFun e ()) ())⟩
  · intro h
    refine ⟨hd,fun hz => h.2 ?_⟩
    ext i j; cases i; cases j; exact hz

def rhsPoly (B : Mid m K) (b : Right m K) (r : Fin m) (i : Line m) :=
  axis r 0 (rPoly B b (Support.all m) 0 i ())

def lhsPoly (a : Left m K) (B : Mid m K) (r : Fin m) (i : Line m) :=
  axis r 0 (lPoly a B (Support.all m) 0 () i)

def edgePoly (B : Mid m K) (b : Right m K) (r i j : Fin m) :=
  axis r 0 (wedgePoly B b (Support.all m) 0 i j)

theorem rhs_bound (q : Line m) : (rhsPoly B b r q).natDegree ≤ 3 :=
  axis_degree (rPoly_degree _ _ _) _

theorem lhs_bound (q : Line m) : (lhsPoly a B r q).natDegree ≤ 3 :=
  axis_degree (lPoly_degree _ _ _) _

theorem edge_bound : (edgePoly B b r i j).natDegree ≤ 9 :=
  axis_degree (wedgePoly_degree _) _

theorem rhs_eval (h : Resolves B (scales (spike r x)) S) (q : Line m) :
    eval x (rhsPoly B b r q) = eval x (denominator B r 0) * moveR B S b q () := by
  rw [rhsPoly,denominator,axis_eval,axis_eval]
  have hh : Resolves (B.map (RingHom.id K)) (scales (spike r x)) S := h
  exact congrFun (congrFun (rPoly_map (b := b) (coeff_eval _) (eval_zero_scale _) hh) q) ()

theorem lhs_eval (h : Resolves B (scales (spike r x)) S) (q : Line m) :
    eval x (lhsPoly a B r q) = eval x (denominator B r 0) * moveL B S a () q := by
  rw [lhsPoly,denominator,axis_eval,axis_eval]
  have hh : Resolves (B.map (RingHom.id K)) (scales (spike r x)) S := h
  exact congrFun (congrFun (lPoly_map (a := a) (coeff_eval _) (eval_zero_scale _) hh) ()) q

theorem edge_eval (h : Resolves B (scales (spike r x)) S) :
    eval x (edgePoly B b r i j) = (eval x (denominator B r 0))^3 *
      wedge (advance B S) (moveR B S b) i j := by
  rw [edgePoly,denominator,axis_eval,axis_eval]
  have hh : Resolves (B.map (RingHom.id K)) (scales (spike r x)) S := h
  exact wedgePoly_map (b := b) (coeff_eval _) (eval_zero_scale _) hh

theorem resolves_origin (B : Mid m K) (r : Fin m) :
    Resolves B (scales (spike r 0)) 0 := by
  rw [spike_zero,scale_zero]; exact Transfer.zero B

end Rank2.Internal.Bridge
