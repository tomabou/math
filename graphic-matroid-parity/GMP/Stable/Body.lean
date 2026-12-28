import GMP.Stable.Lift
import GMP.Compact.Measured

/-! # Cost of the wrapper for an arbitrary body -/

namespace GMP.Compact

open Cost Reduction.ArrayCode Reduction.ArrayCode.Exact

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (f : Body)

theorem finish_nonempty {z : Packed} (h : Compressed G z) (hk : 0 < G.retained.card) :
    let a := f (Reduction.ArrayCode.encode G.pack.reduced)
    (finish (inside f) z).1.size = m ∧
    (finish (inside f) z).2 = 18 + 3*m + 15*a.1.size +
      3*(GMP.decode a.1.size a.1).card + a.2 := by
  let a := f (Reduction.ArrayCode.encode G.pack.reduced)
  have rep := (import_spec (a := a.1) (m := a.1.size) rfl).1
  obtain ⟨sz,price⟩ := lift_price z.1 rep
  rw [h.size] at sz price
  simp only [finish,noSlots_eq G h,branch,hk.ne',decide_false,Bool.false_eq_true,
    ite_false,Cost.frame,Cost.bind,h.graph,inside]
  refine ⟨sz,?_⟩
  rw [price,import_price]
  dsimp only [a]
  omega

theorem empty_cost (hk : G.retained.card = 0) :
    (outer f (Reduction.ArrayCode.encode G)).2 = 120 + 59*n + 517*m := by
  have a : G.active.card = 0 := by have := G.active_le_four; omega
  have h := (compress_spec G).1
  obtain ⟨r,c⟩ := emptyMask_spec G h
  simp only [outer,wrap,Cost.bind,finish,noSlots_eq G h,branch,hk,decide_true,
    ite_true,export_price,r.size,c,compress_price,a]
  omega

/-- The reduced call and its conversion are charged at their actual
sizes. Even an incorrectly sized returned array satisfies this identity. -/
theorem nonempty_cost (hk : 0 < G.retained.card) :
    let a := f (Reduction.ArrayCode.encode G.pack.reduced)
    (outer f (Reduction.ArrayCode.encode G)).2 =
      131 + 59*n + 517*m + 101*G.retained.card + 6*G.active.card +
        15*a.1.size + 3*(GMP.decode a.1.size a.1).card + a.2 := by
  obtain ⟨sz,c⟩ := finish_nonempty G f (compress_spec G).1 hk
  simp only [outer,wrap,Cost.bind,export_price,sz,c,compress_price]
  omega

end GMP.Compact
