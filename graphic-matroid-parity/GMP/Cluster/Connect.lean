import GMP.Cluster.Endpoint
import GMP.Cluster.Selected

/-!
# Scalar realization of boundary paths

The precondition is a candidate tuple containing all odd vertices.
It may include repeated names, extra vertices, and zero padding.
The result uses just those candidates, agrees on every edge of the
expanded tree, and has a scalar bound depending only on the tuple
width and the price of one edge test.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Shell GMP.Queries.Digit GMP.Reduction.ArrayCode

def connect (s : Store) (w : Mask) (k : ℕ) (t : Names k) :=
  Cost.bind (select s w k t) fun a =>
  Cost.bind (Tuple.pair k a) fun z =>
  ret z.2

theorem exprConnect {F E : Type} [Field F] [DecidableEq F] {s : E → Store} {w : E → Mask}
    (v : View F s) (r : Reads F w) (k : ℕ) :
    Expr F (fun z : E × Names k => connect (s z.1) (w z.1) k z.2) := by
  unfold connect
  apply letExpr
  · exact exprSelect v r k
  apply letExpr
  · exact .input (.snd .arg) (Tuple.exprPair k)
  exact .value (Tuple.scalar (.pair .index .index) k) (.snd (.snd .arg))

variable {s : Store} {N c k : ℕ} {W : ℕ → Bit} {w : Mask} {t : Names k}

theorem Candidates.paired (g : Incidence s N) (null : W 0 = 0)
    (r : ReadsMask N c W w) (h : Candidates s N W k t) :
    let z := connect s w k t
    (∀ p ∈ Tuple.list k z.1, Tuple.joined (fun x => x ∈ Tuple.names k t) p) ∧
    (∀ e, Valid N e → Tuple.sum (onPair s e) k z.1 = W e) ∧
    z.2 ≤ 2 + k*(23+3*c+4*k) := by
  let z := (select s w k t).1
  let p := Tuple.pair k z
  obtain ⟨_,joined,steps,total⟩ := Tuple.pair_spec k z
    (fun x => x ∈ Tuple.names k t) (select_subset _ _ _ _)
  have even : Tuple.sum occupied k z = 0 := by
    have one (x : Incidence.Ix N) : occupied (Incidence.vtx x) = 1 := by
      simp [occupied,flag,Incidence.vtx]
    simpa only [one,one_mul,g.even null] using h.complete g r occupied occupied_zero
  have empty : p.1.1 = 0 := by
    rw [total occupied occupied_zero,Tuple.zero_sum joined,add_zero] at even
    by_contra nz
    have yes : occupied p.1.1 = 1 := ite_eq_left nz
    exact one_ne_zero (yes.symm.trans even)
  refine ⟨joined,?_,?_⟩
  · intro e he
    have eval := total (ray s e) (ray_zero s e)
    change Tuple.sum (ray s e) k z =
      ray s e p.1.1 + Tuple.sum (fun a => ray s e a.1 + ray s e a.2) k p.1.2 at eval
    rw [empty,ray_zero,zero_add,Tuple.rays_sum joined] at eval
    have fix (x : Incidence.Ix N) :
        ray s e (Incidence.vtx x) = crossing s e (Incidence.vtx x) 1 :=
      ite_eq_right (Nat.ne_of_gt (Incidence.valid x).1)
    have eq := h.complete g r (ray s e) (ray_zero s e)
    simp only [fix,g.recover null he (show Valid (N+1) 1 from ⟨le_rfl,by omega⟩)] at eq
    exact eval.symm.trans eq
  have selectBound := (select_sum g r h.1).1
  change p.2 ≤ 6*k at steps
  change (select s w k t).2 + (p.2 + 0 + 1) + 1 ≤ _
  nlinarith

end GMP.Cluster
