import NR15.Tier.StudyPins
/-! The meaning of the independent positions of the trial:
their actual ordinal labels form the whole response profile. -/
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

structure Published (pay : D → ℤ) (raw : Finset D → N → F)
    (lookup : I → Finset D) (w : Sequence I F)
    {J : Type} (idx : J → Fin w.length) : Prop where
  inj : Function.Injective (labels lookup w ∘ idx)
  exact : ∃ k, Function.Injective k ∧
    Set.range (labels lookup w ∘ idx) = greedy F raw (Radix.key k pay)
  dis : ∀ j, Set.PairwiseDisjoint (↑(w.get (idx j)).2) lookup
  short : ∀ j, #(w.get (idx j)).2 ≤ 2 * #(labels lookup w (idx j))

variable (known : Known Q T A d raw)
  (valid : ∀ i, Ranked F (applyAt (Q i.val)) (codes stem seed v i) (group i) (r i))
  (stars : Stars (A.table L) h)
  (pr : Highest h ρ ι (Realizes (A.table L) h univ (d ∘ L)) w)
  {π : ↥T → ℕ} (pi : Function.Injective π)
  (id : ∀ i, ι (tip i) = π i.1)
  (hub : ∀ i, ι (h (tip i)) = π i.1)

include child acct sound atlas blank read known valid stars pr pi id hub paid

theorem publish {lev : N → ℤ} {y : Finset D → N → F}
    (level : raw = equalPart lev (fun B => ∑ i ∈ B, pay i) y) :
    Published pay raw lookup w (Subtype.val :
      TF.Index (Wedge.extend L) w → Fin w.length) := by
  have b := TF.guided (d:=d) child atlas paid stars
  obtain ⟨src,e,g⟩ := b.traced pr.ordered
  have f := b.rated pr (TF.improved child atlas paid pi id hub) e
  have t := graded child sound acct known valid pi g f level
  have q : labels lookup w ∘ (Subtype.val : TF.Index (Wedge.extend L) w → Fin w.length) =
      Flag.Ordered.sum group ∘ src := by
    funext j
    simp only [Function.comp_apply,labels,← e j]
    exact collected child blank read _
  refine ⟨by rw [q]; exact t.1,by rw [q]; exact t.2,?_,?_⟩
  · intro i
    rw [← e i]
    exact distinct child acct blank read
  intro i
  rw [labels,← e i]
  exact pins_size child acct atlas blank read _

end NR15.Tier.Study
