import NR15.Flag.OrderedApply
import NR15.Flag.OrderedBattleMerge

/-! Restore the explicit empty channel. A label improvement of a
nonempty tuple cannot return the blank tuple. -/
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


variable [Fintype D] {π : ↥T → ℕ}

include child in
theorem no_win (a : ∀ i,U i) (_ : a ≠ seed) : ¬Wins π r a seed := by
  rintro ⟨j,p,_⟩
  by_cases e : a j = seed j
  · rw [e] at p; exact p.false
  exact p.not_ge ((child j).last _ e).le

include child sound acct sub step raw in
theorem bind_ranked (inj : Function.Injective π)
    (valid : ∀ i, Ranked F (applyAt (Q i.val)) (code (stem i.val) (seed i) (v i)) (group i) (r i))
    (a : Trace F (Wins π r) Trial src cols order) :
    Ranked F (applyAt P) (code j none (extra 0 (L ∘ cols))) (sum group ∘ extra seed src)
      (aboveRank order) := by
  have g := raw.traced a (no_win child)
  have eq : code j none (extra 0 (L ∘ cols)) =
      extra 1 (((spoke F j).comp L) ∘ cols) := by
    funext i
    cases i <;> simp [code,extra]
  have pieces : ∀ i, Catalog F (Value Q i.val) (codes stem seed v i) (group i) (r i) :=
    fun i => (child i).terms
  let owners := fun i : ↥T => own i.val
  have u : Merge (all Q T) group (fun i => fragment (owners i))
      (applyAt P) (sum group) (send M T) := merge sound acct sub pieces step
  have p : Set.PairwiseDisjoint Set.univ owners := by
    intro i _ l _ h
    exact acct.dis (sub i.prop) (sub l.prop) (fun y => h (Subtype.ext y))
  have c : ∀ B x, applyAt P B x → ∀ d ∈ B, ∃ i, d ∈ owners i := by
    rintro B x ⟨_,_,_,y⟩ d t
    obtain ⟨_,_,_,_,z,_⟩ := step.back y
    obtain ⟨i,h,w⟩ := sits acct z sub d t
    exact ⟨⟨i,h⟩,w⟩
  rw [eq]
  exact u.ranked (fun e => separate (e.comp M)) c pieces
    (fun i b h => g.upper i b h h.ne) p inj valid

end NR15.Flag.Ordered
