import NR15.Tier.StudyGraded
/-! Recover a physical selection by listing the ledger marks
of the selected stars. Hub marks are empty. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open NR15.Flag.Ordered NR15.Root.Slots
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {T : Set H}
  {pay : D → ℤ} {own : H → Set D} {stem : H → N}
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)}
  {raw : Finset D → N → F}
  [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))
  (sound : Sound Q T stem) (acct : Account Q T pay own)

open NR15.Root.Flag (Sequence Highest Realizes)
open NR15.Root.DNS.Spine (Stars)
variable [DecidableEq F] [Fintype H] [Fintype D]
  {I : Type} [Fintype I] [DecidableEq I]
  {h : I → I} {tip : All seed → I} {L : I → N → F}
  {ρ ι : I → ℕ} {w : Sequence I F} {lookup : I → Finset D}
  (atlas : TF.Atlas (owner seed) h tip stem (vector seed v) L)
  (paid : ∀ i, ρ (tip i) = priority seed r i)
  (blank : ∀ i, lookup (h (tip i)) = ∅)
  (read : ∀ i, lookup (tip i) = group i.1 i.2.val)

def labels (lookup : I → Finset D) (w : Sequence I F) (i : Fin w.length) :=
  (w.get i).2.biUnion lookup

include child blank read

theorem collected (a : ∀ i,U i) :
    (TF.pins h tip (select seed a)).biUnion lookup = Flag.Ordered.sum group a := by
  ext j
  rw [Flag.Ordered.sum,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨i,m,x⟩
    obtain ⟨k,y,rfl|rfl⟩ := TF.Axes.mem.mp m
    · rw [blank] at x
      exact False.elim (notMem_empty j x)
    rw [read,(mem_select _ _ _).mp y] at x
    exact ⟨_,mem_univ _,x⟩
  rintro ⟨i,_,x⟩
  have u : a i ≠ seed i := by
    intro e
    rw [((child i).clear _).mpr e] at x
    exact notMem_empty _ x
  let k : All seed := ⟨i,⟨a i,u⟩⟩
  refine ⟨tip k,TF.Axes.mem.mpr ⟨_,(mem_select _ _ _).mpr rfl,Or.inr rfl⟩,?_⟩
  rw [read]
  exact x

include acct

theorem distinct {a : ∀ i,U i} :
    Set.PairwiseDisjoint (↑(TF.pins h tip (select seed a))) lookup := by
  intro i m j n e
  change Disjoint (lookup i) (lookup j)
  obtain ⟨k,y,rfl|rfl⟩ := TF.Axes.mem.mp m
  · simp [blank]
  obtain ⟨l,z,rfl|rfl⟩ := TF.Axes.mem.mp n
  · simp [blank]
  have q : k.1.val ≠ l.1.val := fun u =>
    e (congrArg tip ((select seed a).prop y z u))
  rw [read,read]
  obtain ⟨_,_,_,_,y⟩ := (child k.1).terms.actual k.2.val
  obtain ⟨_,_,_,_,z⟩ := (child l.1).terms.actual l.2.val
  exact Finset.disjoint_left.mpr fun _ s t => Set.disjoint_left.mp
    (acct.dis k.1.prop l.1.prop q) ((acct.price _ k.1.prop y).1 s)
      ((acct.price _ l.1.prop z).1 t)

end NR15.Tier.Study
