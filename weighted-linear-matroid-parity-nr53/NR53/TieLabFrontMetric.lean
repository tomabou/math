import NR53.TerminalInterior

/-! Project the interior while discarding arbitrary private prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched

namespace Terminal
open Matrix Finset Skew Phys Phase
open scoped Classical symmDiff
variable {F V : Type} [Field F] [Fintype V] {r p h b n : ℕ} {A : Mat F r p}
  {D : Mat F (r+h+h) (p+h)} {J K : Selection p} {w : Fin p → ℤ}
  {Z : Table F (p+h) b V} {u : Fin (p+h) × Bool → ℤ}
variable {G : Trail V}

variable {W : Fin (p+h) → ℤ}

theorem front_metric (e : ∀ i : Fin p, W (i.castAdd h) = w i) (ex : Extension A D)
    (q : Z.Interior G D (Extra.encode J univ) W) :
    (smaller Z).Interior (G.pull fun i => some (embed Z i)) A J w := by
  refine ⟨project_shape q.fits,q.row,?_,fun i => q.even (embed Z i),?_⟩
  · intro i
    have a := q.sum_price (i.castAdd h)
    simpa only [Extra.mem_first,e] using! a
  intro K
  rw [retained,q.bases,ex]
  simp

end Terminal

end NR53.Branched
