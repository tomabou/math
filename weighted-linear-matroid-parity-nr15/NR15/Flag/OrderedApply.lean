import NR15.Flag.OrderedBind
import NR15.Flag.OrderedTraced
import NR15.Flag.OrderedBuild

/-! Physical box construction given an ordered trial with arbitrary
admissible output order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i : Pick seed m} {a b : SideChoice seed m}

open Module
variable {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} [Fintype H]
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

variable (sound : Sound Q R stem) (acct : Account Q R pay own)
    (sub : T ⊆ R) (step : Step Q T P M j)
    {L : (N → F) →ₗ[F] (N → F)} {x : (∀ i,U i) → N → F}
    (raw : Raw j seed (matrix M stem seed v) (sheet A d stem seed v) L (ordered r seed m))

local notation "Chosen" =>
  greedy F (matrix M stem seed v) (ordered r seed m)
local notation "Trial" => sheet A d stem seed v
local notation "Score" => ordered r seed m

variable {I : Type} [Finite I] [DecidableEq I] {src : I → ∀ i,U i}
    {cols : I → N → F} {order : I → ℕ}

include child in
theorem last (a : ∀ i,U i) (n : a ≠ seed) : ¬Weak r a seed := by
  intro h
  apply n
  funext i
  rcases h i with e|e
  · exact e.symm
  exact by_contradiction fun q => e.not_ge ((child i).last _ q).le

include child sound acct sub step raw in
theorem bind (a : Trace F (Weak r) Trial src cols order) :
    Box P j none (extra 0 (L ∘ cols)) (sum group ∘ extra seed src) (aboveRank order) := by
  have g := raw.traced a (last child)
  have eq : code j none (extra 0 (L ∘ cols)) =
      extra 1 (((spoke F j).comp L) ∘ cols) := by
    funext i
    cases i <;> simp [code,extra]
  have pieces : ∀ i, Catalog F (Value Q i.val) (codes stem seed v i) (group i) (r i) :=
    fun i => (child i).terms
  refine ⟨?_,?_,g.sorted,?_,?_,rfl,?_⟩
  · rw [eq]
    exact (merge sound acct sub pieces step).traced
      (fun e => separate (e.comp M)) seed pieces g
  · rw [eq]
    exact g.indep
  · rintro (_|i) e
    · exact (e rfl).elim
    exact Nat.zero_lt_succ _

  · rintro (_|i)
    · exact (all_blank child seed).trans (by simp)
    rw [Function.comp_apply,extra,all_blank child]
    exact ⟨fun z => (a.active raw.zero i z).elim,by simp⟩
  rintro (_|i)
  · exact rfl
  exact raw.used_free a i

end NR15.Flag.Ordered
