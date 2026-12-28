import GMP.Compact.Measured
import GMP.Stable.Body

/-!
# Exact cost on the original labels

Only the length of the answer is needed from the reduced call.
The formula can use either the number of selected reduced labels or
the number of selected original labels in the visible output.
-/

namespace GMP.Compact

open Reduction.ArrayCode

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (f : Body)

/-- Exact cost of the wrapper and its only inner call, if any. -/
theorem exact (size : 0 < G.retained.card →
    (f (GMP.encode G.pack.reduced)).1.size = G.retained.card) :
    (outer f (GMP.encode G)).2 =
      (if G.retained.card = 0 then 120 + 59*n + 517*m
       else 131 + 59*n + 517*m + 116*G.retained.card + 6*G.active.card +
         3*(GMP.decode G.retained.card (f (GMP.encode G.pack.reduced)).1).card) + term G f := by
  unfold term
  by_cases he : G.retained.card = 0
  · rw [ite_eq_left he,ite_eq_left he,Nat.add_zero]
    exact empty_cost G f he
  have hk := Nat.pos_of_ne_zero he
  rw [ite_eq_right he,ite_eq_right he]
  have sz : (f (Reduction.ArrayCode.encode G.pack.reduced)).1.size = G.retained.card := size hk
  simp only [GMP.encode]
  rw [nonempty_cost G f hk,sz]
  omega

/-- Relabelling the selected pairs preserves their count. -/
theorem returned_eq (hk : 0 < G.retained.card)
    (sz : (f (GMP.encode G.pack.reduced)).1.size = G.retained.card) :
    (GMP.decode m (outer f (GMP.encode G)).1).card =
      (GMP.decode G.retained.card (f (GMP.encode G.pack.reduced)).1).card := by
  have h := (compress_spec G).1
  have result := (export_spec (lift_spec G h (import_spec sz).1).1).1
  simp only [GMP.encode] at result ⊢
  simp only [outer,wrap,Cost.bind,finish,noSlots_eq G h,Cost.branch,hk.ne',
    decide_false,Bool.false_eq_true,ite_false,Cost.frame,h.graph,inside,
    result,GMP.decode_mask,Instance.Packing.card_lift]

/-- A second form uses the returned mask in original input order. -/
theorem exact_outer (size : 0 < G.retained.card →
    (f (GMP.encode G.pack.reduced)).1.size = G.retained.card) :
    (outer f (GMP.encode G)).2 =
      (if G.retained.card = 0 then 120 + 59*n + 517*m
       else 131 + 59*n + 517*m + 116*G.retained.card + 6*G.active.card +
         3*(GMP.decode m (outer f (GMP.encode G)).1).card) + term G f := by
  rw [GMP.Compact.exact G f size]
  by_cases he : G.retained.card = 0
  · simp only [he,ite_true]
  have hk := Nat.pos_of_ne_zero he
  rw [returned_eq G f hk (size hk)]

private theorem inequality (n m a k q t : ℕ) (ha : a ≤ n) (hk : k ≤ m) (hq : q ≤ k) :
    let cost := (if k = 0 then 120 + 59*n + 517*m
         else 131 + 59*n + 517*m + 116*k + 6*a + 3*q) + t
    let limit := 131 + 65*n + 636*m + t
    cost ≤ limit ∧ (cost = limit ↔ 0 < m ∧ a = n ∧ k = m ∧ q = m) := by
  dsimp only
  split <;> omega

/-- Recover the uniform estimate and characterize its equality case. -/
theorem tight (size : 0 < G.retained.card →
    (f (GMP.encode G.pack.reduced)).1.size = G.retained.card) :
    let cost := (outer f (GMP.encode G)).2
    let limit := 131 + 65*n + 636*m + term G f
    cost ≤ limit ∧
      (cost = limit ↔
        0 < m ∧ G.active.card = n ∧ G.retained.card = m ∧
        (GMP.decode G.retained.card (f (GMP.encode G.pack.reduced)).1).card = m) := by
  have q : (GMP.decode G.retained.card (f (GMP.encode G.pack.reduced)).1).card ≤
      G.retained.card := by
    simpa using Finset.card_le_univ (GMP.decode G.retained.card (f (GMP.encode G.pack.reduced)).1)
  rw [GMP.Compact.exact G f size]
  exact inequality _ _ _ _ _ _ G.active_le G.retained_le q

end GMP.Compact

namespace GMP.Reduction.ArrayCode.Exact

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (p : GMP.Solver)

/-- Specialization to the fixed-record public Boolean solver. -/
theorem public_price (size : 0 < G.retained.card →
    (p.run (encode G.pack.reduced)).1.size = G.retained.card) :
    ((publicSolver p).run (encode G)).2 =
      (if G.retained.card = 0 then 120 + 59*n + 517*m
       else 131 + 59*n + 517*m + 116*G.retained.card + 6*G.active.card +
         3*(GMP.decode m ((publicSolver p).run (encode G)).1).card) + reducedTime G p :=
  Compact.exact_outer G p.run size

end GMP.Reduction.ArrayCode.Exact
