import NR15.Root.RealmNested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}

theorem Within.reduce (w : Within K rank o a W S) (r : Realm rank o a S h)
    (z : ∀ X ⊆ S, Path.Choice h id X → ∀ Q ⊆ namesOf Y W, Nonsingular K (X ∪ Q) → X ⊆ T) :
    Within K rank o a W T := by
  intro b p Z t v
  have s := w _ p _ t v
  rw [next_eq] at v
  exact z _ s (r.choice s) _ (image_mono _ t) v


variable (w : Claim (remaining M o a U) rank o a S D h W R V e i x P)
    (d : Delivered (remaining M o a U) rank o a S W V e i x P b Z)
    (g : Slots.First rank o) (v : Nonsingular (augmented M) (used o a U))
    (p₀ : Disjoint U W)
include w d g v p₀

theorem Claim.passage (u : Alt M) (k : Hall.Range V e)
    (n : NoCycle (remaining M o b (U ∪ Z)) rank o b) :
    Hall.Passage (remaining M o a U) (remaining M o b (U ∪ Z)) h (activeOwner rank o b S)
      (priority I rank) (convert I Y) S (namesOf Y W) (activeSet rank o b S)
      (activeSet rank o b S ∪ namesOf Y (W \ Z)) R V e (pair (pivot I o a i) x) P := by
  have t := w.realm.slice subset_union_left w.file.yard.all
  have y := w.flush d g v p₀ u
  refine ⟨w.ok,k,?_,y,subset_union_left,?_,?_⟩
  · rw [← d.charged]
    exact t.morph g d.rise w.file.yard (d.charged.symm ▸ w.ok.found.2.1) y.post n
  · rw [← d.reserved,← names_remove]
    exact subset_union_right
  rw [← d.reserved,← names_remove]
  exact (active_realm rank o b S).disjoint

end NR15.Root.Board
