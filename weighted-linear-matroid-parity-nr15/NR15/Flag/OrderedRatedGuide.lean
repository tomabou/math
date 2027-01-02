import NR15.Flag.OrderedGuide
import NR15.Flag.OrderedRatedApply
import NR15.Root.Highest

/-! Use the strengthened local solver only in the comparison step.
All successful rays and test vectors are unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}


variable {ι : I → ℕ} {ord : A → A → Prop}
    (b : Guide R h ρ embed encode rel raw) (q : Highest h ρ ι R w)
    (u : ∀ a b, ord a b → NR15.Root.Flag.Higher h ρ ι (encode a) (encode b))

include b q u
theorem Guide.rated {src : Index embed w → A}
    (e : ∀ i, encode (src i) = (w.get i.val).2) :
    Trace F ord raw src (cols embed w) (rank embed w) := by
  apply Queried.trace
  refine ⟨greedy_indep F (read embed w) Function.injective_id,
    reverse_inj Subtype.val_injective,?_,?_,?_⟩
  · intro x g a
    exact by_contradiction fun n => q.ordered.skip _ (lost g) _ ((b.hits _ _).mpr n)
  · intro i x d m
    apply (b.hits _ _).mp
    rw [e]
    exact q.ordered.found _ _ _ (split i.val) _ (first d) (by rw [pair]; exact m)
  intro i x d m a y t
  apply b.inj
  rw [e]
  have g := u _ _ y
  rw [e] at g
  exact q.forward _ _ _ (split i.val) _ (first d)
    (by rw [pair]; exact m) _ g ((b.hits _ _).mpr t)

end NR15.Flag.Ordered.TF
