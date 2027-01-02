import NR15.Tier.StudyLex
import NR15.Flag.OrderedRatedBridge
/-! Combine the label dictionaries using the actual terminal
test. The ambient responses need not be given numerically. -/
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

def collectAt (T : Set H) [Fintype ↥T] (A : Wedge.Form F (N → F))
    (d : Dual F (N → F)) (t : ↥T → Channel F N) :=
  Tree.test A d ((univ.toList.map t).prod)

theorem as_sheet :
    Flag.Ordered.form (codes stem seed v) (collectAt T A d) =
      sheet A d stem seed v := by
  funext a
  have p := product_eq seed a stem v (LinearMap.id)
  exact congrArg (Tree.test A d) p

theorem multi : Multi F (collectAt T A d) :=
  fun e => NR15.Root.Tags.separate (e.comp (Tree.test A d))

def Known (Q : H → Tagged F N D) (T : Set H) (A : Wedge.Form F (N → F))
    (d : Dual F (N → F)) (raw : Finset D → N → F) :=
  ∀ B, ∃ w b x y, Use Q T B w b x y ∧ Tree.test A d y = raw B

variable (known : Known Q T A d raw)
include known acct

theorem tag_cover (B : Finset D) : ∀ l ∈ B, ∃ i : ↥T, l ∈ own i.val := by
  obtain ⟨_,_,_,_,h,_⟩ := known B
  intro l u
  obtain ⟨i,p,q⟩ := sits acct h (Set.Subset.refl _) _ u
  exact ⟨⟨i,p⟩,q⟩

include child sound

theorem merge [Fintype H] :
    Flag.Ordered.Merge (all Q T) group (fun i => fragment (own i.val))
      (graph raw) (Flag.Ordered.sum group) (collectAt T A d) := by
  have pieces : ∀ i, Catalog F (Value Q i.val) (codes stem seed v i) (group i) (r i) :=
    fun i => (child i).terms
  have z := parts acct (Set.Subset.refl _) pieces
  refine ⟨fun _ => ⟨_,rfl⟩,?_,z,?_⟩
  · rintro B _ rfl
    obtain ⟨_,_,_,_,h,y⟩ := known B
    obtain ⟨t,e,f⟩ := unroll sound acct h univ.toList (Set.Subset.refl _)
      (fun i h => ⟨⟨i,h⟩,mem_toList.mpr (mem_univ _),rfl⟩) (nodup_toList _)
    exact ⟨t,fun i => e _ (mem_toList.mpr (mem_univ _)),(congrArg (Tree.test A d) f).trans y⟩
  intro a B _ _ u
  have le (i : ↥T) : group i (a i) ⊆ block own T i B := by
    rw [← z a i]
    exact filter_subset_filter _ u.1
  refine ⟨le,?_⟩
  obtain ⟨k,h,m⟩ := exists_of_ssubset u
  obtain ⟨i,q⟩ := tag_cover acct known B _ h
  refine ⟨i,le i,fun b => m ?_⟩
  exact mem_biUnion.mpr ⟨i,mem_univ _,b (mem_filter.mpr ⟨h,q⟩)⟩

end NR15.Tier.Study
