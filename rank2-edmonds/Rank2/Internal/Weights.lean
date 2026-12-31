import Rank2.Internal.Axis

/-! Propagating the actual polynomial degree of a path product.
This concerns only the symbolic proof of avoidance. At run time each
tree ratio is computed from its two numerical interactions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree orient)
open Polynomial

variable {m : ℕ} {K : Type} [Field K] {s : Support m}
    {T : Tree s} {r i j : Fin m} {x : K}
    {b : Right m K} {B S : Mid m K}

def step (B : Mid m K) (r : Fin m) (x : K) := res B (scales (spike r x))

def moved (B : Mid m K) (r : Fin m) (x : K) := advance B (step B r x)

def rhs (B : Mid m K) (b : Right m K) (r : Fin m) (x : K) := moveR B (step B r x) b

def prediction (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m) (x : K) :=
  T.predicted (moved B r x) (rhs B b r x)

def Domain (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m) (x : K) : Prop :=
  regular B (scales (spike r x)) ∧ Safe T (moved B r x) (rhs B b r x)

theorem step_zero (B : Mid m K) (r : Fin m) : step B r 0 = 0 :=
  (resolves_origin B r).res_eq

theorem prediction_zero (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m) :
    prediction T B b r 0 = T.predicted B b := by
  simp [prediction,rhs,moved,step_zero,advance,moveR]

theorem domain_zero (h : Safe T B b) (r : Fin m) : Domain T B b r 0 := by
  refine ⟨(resolves_origin B r).regular,?_⟩
  simpa [moved,rhs,step_zero,advance,moveR] using h

theorem ratio_degree (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m)
    (hi : s i = true) (hn : i ≠ T.root) :
    QuotientOn (Domain T B b r) 9 (fun x => T.ratio (moved B r x) (rhs B b r x) i) := by
  refine ⟨-edgePoly B b r (T.parent i) i, edgePoly B b r i (T.parent i),
    by simpa using (edge_bound (B := B) (b := b) (r := r) (i := T.parent i) (j := i)),
    edge_bound,?_⟩
  intro x hx
  have he := of_regular hx.1
  have hd : eval x (denominator B r 0) ≠ 0 := den_regular.mpr hx.1
  have hf := (hx.2.edges i hi hn).2
  rw [orient_eq] at hf
  rw [eval_neg,edge_eval he,edge_eval he]
  refine ⟨mul_ne_zero (pow_ne_zero 3 hd) hf,?_⟩
  dsimp only
  rw [Tree.ratio,orient_eq,orient_eq]
  let d := eval x (denominator B r 0)
  let p := wedge (moved B r x) (rhs B b r x) (T.parent i) i
  let q := wedge (moved B r x) (rhs B b r x) i (T.parent i)
  change -(d^3 * p) = d^3 * q * (-p/q)
  rw [mul_assoc, mul_div_cancel₀ _ hf,mul_neg]

theorem weight_degree (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m)
    (hi : s i = true) :
    QuotientOn (Domain T B b r) (9*m) (fun x => T.weight (moved B r x) (rhs B b r x) i) := by
  apply QuotientOn.mono (n := 9*T.depth i) _ (Nat.mul_le_mul_left _ (T.depth_lt_size hi).le)
  refine T.descend (P := fun i => QuotientOn (Domain T B b r) (9*T.depth i)
    (fun x => T.weight (moved B r x) (rhs B b r x) i)) ?_ ?_ i hi
  · simp only [Tree.weight_root]
    exact QuotientOn.const _
  · intro j hj hn hp
    rw [T.up j hj hn,Nat.mul_succ]
    exact (hp.mul (ratio_degree T B b r hj hn)).congr
      (fun x _ => (T.weight_step _ _ hj hn).symm)

theorem rhs_degree (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m) (q : Line m) :
    QuotientOn (Domain T B b r) 3 (fun x => rhs B b r x q ()) := by
  refine ⟨rhsPoly B b r q,denominator B r 0,rhs_bound _,(den_bound ..).trans (by decide),?_⟩
  intro x hx
  exact ⟨den_regular.mpr hx.1,rhs_eval (of_regular hx.1) q⟩

theorem perp_degree (T : Tree s) (B : Mid m K) (b : Right m K) (r i : Fin m) (p : Fin 2) :
    QuotientOn (Domain T B b r) 3 (fun x => Forest.perp (col (rhs B b r x) i) () p) := by
  by_cases h : p = 0
  · simp only [Forest.perp,Matrix.of_apply,h,ite_true,col_apply]
    exact (rhs_degree T B b r _).neg
  · simp only [Forest.perp,Matrix.of_apply,h,ite_false,col_apply]
    exact rhs_degree T B b r _

theorem prediction_degree (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m)
    (q : Line m) :
    QuotientOn (Domain T B b r) (9*m+3) (fun x => prediction T B b r x () q) := by
  cases e : s q.1
  · simp only [prediction,Tree.predicted,Matrix.of_apply,e,Bool.false_eq_true,ite_false]
    exact QuotientOn.const _
  · simp only [prediction,Tree.predicted,Matrix.of_apply,e,ite_true]
    exact (weight_degree T B b r e).mul (perp_degree T B b r q.1 q.2)

end Rank2.Internal.Bridge
