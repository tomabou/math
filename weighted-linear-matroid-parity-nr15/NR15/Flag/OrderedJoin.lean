import NR15.Flag.OrderedSelect

/-! Full local merge theorem. A priority-respecting triangular copy
of a greedy product yields an ordered box at the parent, recording
the union of the original supports. -/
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

def codes (stem : H → N) (seed : ∀ i,U i) (v : ∀ i,U i → N → F) :=
  fun i : ↥T => code (stem i.val) (seed i) (v i)
def matrix (M : Channel F N →ₗ[F] Channel F N) (stem : H → N)
    (seed : ∀ i,U i) (v : ∀ i,U i → N → F) :=
  form (codes stem seed v) (send M T)

variable (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))
  (sound : Sound Q R stem) (acct : Account Q R pay own)
  (sub : T ⊆ R) (step : Step Q T P M j)
  (earlier : ∀ a b, Weak r a b → b ≠ a → key b < key a)
  {out : ↥(greedy F (matrix M stem seed v) key) → Channel F N}
  {order : ↥(greedy F (matrix M stem seed v) key) → ℕ}

include child in
theorem all_blank (a : ∀ i,U i) :
    sum group a = ∅ ↔ a = seed := by
  constructor
  · intro e
    funext i
    apply ((child i).clear _).mp
    apply eq_empty_of_forall_notMem
    intro l h
    have q : l ∈ sum group a := mem_biUnion.mpr ⟨_,mem_univ _,h⟩
    rw [e] at q
    exact notMem_empty _ q
  rintro rfl
  apply eq_empty_of_forall_notMem
  intro l h
  obtain ⟨i,_,m⟩ := mem_biUnion.mp h
  rw [((child i).clear _).mpr rfl] at m
  exact notMem_empty _ m

include child in
theorem first (a : ∀ i,U i) : Weak r seed a := by
  intro i
  by_cases e : a i = seed i
  · exact Or.inl e
  exact Or.inr ((child i).last _ e)

include step in
theorem blank_matrix (stem : H → N) (seed : ∀ i,U i) (v : ∀ i,U i → N → F) :
    matrix M stem seed v seed = 1 := by
  obtain ⟨_,_,_,z⟩ := step.send (Use.empty T)
  simpa [matrix,form,send,evaluate,codes,code] using step.blank z

include child sound acct sub step earlier in
theorem join (inj : Function.Injective key)
    (copy : Copy F (matrix M stem seed v) key out)
    (normal : ∀ i, i.val = seed → out i = 1)
    (sort : ∀ i k, order i < order k ↔ key k.val < key i.val) :
    ∃ i, i.val = seed ∧ Box P j i (fun k => response (coord F j) (out k))
      (sum group ∘ Subtype.val) order := by
  have pieces : ∀ i, Catalog F (Value Q i.val) (codes stem seed v i) (group i) (r i) :=
    fun i => (child i).terms
  have t := (merge sound acct sub pieces step).combine (fun e => separate (e.comp M)) seed pieces earlier copy sort

  have low (i k : ↥(greedy F (matrix M stem seed v) key)) (q : sum group i.val = ∅)
      (n : i ≠ k) : order i < order k := by
    apply (sort i k).mpr
    apply earlier
    · rw [(all_blank child i.val).mp q]
      exact first child _
    exact fun a => n (Subtype.ext a.symm)
  have tot : Function.Injective order := by
    intro i k e
    apply Subtype.ext
    apply inj
    exact le_antisymm (le_of_not_gt fun l => (ne_of_lt ((sort i k).mpr l)) e)
      (le_of_not_gt fun l => (ne_of_lt ((sort k i).mpr l)) e.symm)
  obtain ⟨i,q,g⟩ := t.restores step low
    (fun k h => normal k ((all_blank child k.val).mp h)) (copy.independent inj) tot
  exact ⟨i,(all_blank child i.val).mp q,g⟩

end NR15.Flag.Ordered
