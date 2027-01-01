import FastLDMI.Tier.Focus.Shape

/-! # The dense width depends only on the actual cut parameter -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}

open Stream Material MM MM.Schur Polar.Frontier TimeSplit Sweep
variable {m n k H : ℕ} {e : V ≃ Fin m} {w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}
  {F : Jobs V K k} {i₀ j₀ : Fin k}
  {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}


omit [Field K] in
theorem filtered (t : Policy) (s : Traverse.Entry V K) {i : Fin (m+n)}
    (e : V ≃ Fin m) (g : i.val < m) :
    (if big t s then flagged (area n e s i) else 0) = hits t s (e.symm ⟨i.val,g⟩) := by
  by_cases a : big t s <;> simp [hits,area,g,a,flagged]

theorem measure (r : Axis V) (w : Walk t y p q es x a b) (e : V ≃ Fin m)
    (u : ∀ s ∈ es, Packed e s) (v : t.limit = some H) :
    let ys := (emitUpper t r e es.get).val
    Legal ys H ∧ Material.width ys ≤ es.length+breadth ys ∧
      breadth ys ≤ 4*(a-p) ∧ ys.length ≤ (b-q)+m^2+6*es.length := by
  rw [emit_val]
  obtain ⟨g,d,f,l,h⟩ := upper_shape t r e (fun i => Path.records w _ (es.get_mem i))
    (fun i => u _ (es.get_mem i)) es.length le_rfl
  rw [set_all,sum_get es (fun s => s.charge.1)] at f
  rw [set_all,sum_get es (fun s => s.charge.2),sum_get es (pairs r)] at l
  have k : Fintype.card V = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  have t₀ := Path.total w r
  rw [k] at t₀
  have j := w.paid
  refine ⟨⟨g,?_⟩,d,by omega,by omega⟩
  intro i
  rw [h,set_all]
  by_cases a : i.val < m
  · simp only [filtered t _ e a]
    rw [sum_get es (fun j => hits t j (e.symm ⟨i.val,a⟩))]
    exact height w v _
  simp [area,a,flagged]


end
end FastLDMI.Tier.Focus
