import NR53.TerminalCompact
import NR53.TerminalBasis

/-! Restrict the metric witness and the table together when removing the private pairs of the previous digit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
open Matrix Finset Skew Phys Phase
open scoped Classical symmDiff
variable {F V : Type} [Field F] [Fintype V] {r p h b n : ℕ} {A : Mat F r p}
  {D : Mat F (r+h+h) (p+h)} {J K : Selection p} {w : Fin p → ℤ}
  {Z : Table F (p+h) b V} {u : Fin (p+h) × Bool → ℤ}
variable {G : Trail V}

theorem kept_site {i : Space p b} (q : (smaller Z).fixedSite i) :
    Z.fixedSite (embed Z i) := by
  rcases q with h|⟨e,u,rfl⟩
  · exact .inl h
  exact .inr ⟨e,u,rfl⟩

theorem project_shape (q : Z.Projected G (basisSide (Extra.encode J univ)) pairTag) :
    (smaller Z).Projected (G.pull fun i => some (embed Z i)) (basisSide J) pairTag := by
  refine ⟨?_,?_,?_,q.signs,q.across,q.raised,q.split,nesting q.nested,
    q.alt.pull _,fun i j a => q.legal (embed Z i) (embed Z j) a,
    fun i b => q.depth (embed Z i) (kept_site b),
    fun i j a b => q.dist (embed Z i) (embed Z j) (kept_site a) (kept_site b)⟩
  · intro i
    change Z.side (Z.names.first (liftPair h i)) = _
    rw [q.realSide]
    simp [basisSide,liftPair]
  · intro i j e
    exact q.together (liftPair h i) (liftPair h j) (congrArg (liftPair h) e)
  intro i j e
  exact q.paired (liftPair h i) (liftPair h j) (congrArg (liftPair h) e)

end NR53.Branched.Terminal
