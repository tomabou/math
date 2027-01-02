import NR15.Tier.StudyMerge
/-! Merge a pair of matching traces and obtain a single physical
priority for every extended label recorded by the last flat run. -/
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

variable {I : Type} [Finite I] {src : I → ∀ i,U i}
  {w : I → N → F} {ρ : I → ℕ} {π : ↥T → ℕ}
  [Fintype H] [Fintype D] (known : Known Q T A d raw)
  (valid : ∀ i, Ranked F (applyAt (Q i.val)) (codes stem seed v i) (group i) (r i))
  (pi : Function.Injective π)
  (g : Trace F (Weak r) (sheet A d stem seed v) src w ρ)
  (f : Trace F (Wins π r) (sheet A d stem seed v) src w ρ)
include child sound acct known valid pi g f

theorem graded {lev : N → ℤ} {y : Finset D → N → F}
    (level : raw = equalPart lev (fun B => ∑ i ∈ B, pay i) y) :
    Function.Injective (Flag.Ordered.sum group ∘ src) ∧
    ∃ k, Function.Injective k ∧ Set.range (Flag.Ordered.sum group ∘ src) =
      greedy F raw (Radix.key k pay) := by
  have q := merge child sound acct known
  have pieces : ∀ i, Catalog F (Value Q i.val) (codes stem seed v i) (group i) (r i) :=
    fun i => (child i).terms
  have w₀ : Trace F (Weak r)
      (Flag.Ordered.form (codes stem seed v) (collectAt T A d)) src w ρ := by
    rwa [as_sheet]
  have z := q.traced multi seed pieces w₀
  have a : Set.PairwiseDisjoint Set.univ (fun i : ↥T => own i.val) := by
    intro i _ l _ h
    exact acct.dis i.prop l.prop (fun y => h (Subtype.ext y))
  obtain ⟨k,b,t⟩ := q.ranked multi (fun B _ _ => tag_cover acct known B)
    pieces (src:=src) (v:=w) (rank:=ρ) (fun i B h => by
      change Flag.Ordered.form (codes stem seed v) (collectAt T A d) B ∈ _
      rw [as_sheet]
      exact f.upper i B h h.ne) a pi valid
  exact ⟨inject z g.indep g.sorted,k,b,weighted_lex b g.indep z t level⟩

end NR15.Tier.Study
