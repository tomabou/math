import NR15.Flag.OrderedBox
import NR15.Root.Compact

/-! A compact ordered flag supplies the precise dynamic root
dictionary, with no assumptions on numerical weights of the entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  {Y : Pillar R f → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {label : ∀ i, Y i → Selection p} {v : ∀ i, Y i → Fin n → F}
  {owner : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}
  {fee : Fin p → ℤ}

theorem candidates (a : Canonical Q P owner raw)
    (acct : Account Q (others R f) fee (fun i => {j | (owner j).val = i}))
    (box : ∀ i, Box (Q i.val) (R.hub i.val) (o i) (v i) (label i) (rank i)) :
    Candidates owner raw o v label rank := by
  have owns (i : Pillar R f) (y : Y i) (j : Fin p) (k : j ∈ label i y) : owner j = i := by
    obtain ⟨_,_,_,_,q⟩ := (box i).terms.actual y
    exact Subtype.ext ((acct.price _ i.prop q).1 k)
  refine ⟨⟨owns,?_,?_⟩,fun i y m => (box i).last y (Ne.symm m),
    fun i y => ((box i).clear y).mp⟩
  · intro i y
    exact (box i).terms.leading _ _ (a.local_on i _ (owns i y))
  intro i y D d h
  exact (box i).terms.strict _ _ _ (a.local_on _ _ d) h

end NR15.Flag.Ordered
