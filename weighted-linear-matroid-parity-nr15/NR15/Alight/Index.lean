import NR15.Revive.Extend
import NR15.Retest.Complete
import NR15.Buckets.Charge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}

namespace Alight
def fullRows (b : Board) := panel b 0 (extent b)
def seq (b : Board) (β : Bool) := side (fullRows b) β
def cutoff (b : Board) (w : Mem ℕ) (j : ℕ) := countAt b (w j) (ink b j)
def spot (b : Board) (w : Mem ℕ) (j k : ℕ) :=
  (seq b (ink b j)).2 (cutoff b w j - (k+1))

theorem listing (b : Board) (β : Bool) :
    Entries (region b 0 (extent b) β) (seq b β) := displayed ..
theorem seq_count (b : Board) (β : Bool) :
    (seq b β).1 = countAt b (extent b) β := (listing ..).card.symm

theorem section_iff :
    i ∈ region b 0 j β ↔ i ∈ rows b ∧ i < j ∧ (β = true ∨ hue b i = true) := by
  simp [in_region,mem_pane,and_assoc]

theorem count_mono (l : i ≤ j) : countAt b i β ≤ countAt b j β :=
  card_le_card fun _ g => by
    obtain ⟨h,t₀,u⟩ := section_iff.mp g
    exact section_iff.mpr ⟨h,t₀.trans_le l,u⟩

theorem count_bound (b : Board) (i : ℕ) (β : Bool) :
    countAt b i β ≤ (seq b β).1 := by
  rw [seq_count];refine card_le_card ?_
  intro j v
  obtain ⟨g,_,a⟩ := section_iff.mp v
  exact section_iff.mpr ⟨g,(row.mp g).1,a⟩

theorem rank_spec (v : k < (seq b β).1) :
    k < countAt b i β ↔ (seq b β).2 k < i := by
  let z := seq b β
  have a := listing b β
  have y (j) (t : j < z.1) : z.2 j ∈ region b 0 (extent b) β := a.atIndex t
  have fy (j) (t : j < z.1) (r : z.2 j < i) : z.2 j ∈ region b 0 i β :=
    section_iff.mpr ⟨(section_iff.mp (y _ t)).1,r,(section_iff.mp (y _ t)).2.2⟩
  constructor
  · intro g
    by_contra! t
    have u : region b 0 i β ⊆ (range k).image z.2 := by
      intro j w
      obtain ⟨v₁,l,r⟩ := section_iff.mp w
      obtain ⟨h,d,rfl⟩ := (a.mem j).mp (section_iff.mpr ⟨v₁,(row.mp v₁).1,r⟩)
      refine mem_image.mpr ⟨h,mem_range.mpr ?_,rfl⟩
      rcases lt_trichotomy h k with e|e|e
      · exact e
      · subst h;exact (t.not_gt l).elim
      exact (t.not_gt ((a.order _ _ e d).trans l)).elim
    exact g.not_ge ((card_le_card u).trans (card_image_le.trans (card_range _).le))
  intro g
  change z.2 k < i at g
  have d : (range (k+1)).image z.2 ⊆ region b 0 i β := by
    intro j w
    obtain ⟨l,u,rfl⟩ := mem_image.mp w
    rcases (Nat.le_of_lt_succ (mem_range.mp u)).eq_or_lt with h|h
    · exact h ▸ fy k v g
    exact fy _ (h.trans v) ((a.order _ _ h v).trans g)
  have inj : Set.InjOn z.2 ↑(range (k+1)) := by
    intro p hp q hq e
    rcases lt_trichotomy p q with u|u|u
    · exact False.elim ((a.order _ _ u ((mem_range.mp hq).trans_le v)).ne e)
    · exact u
    exact False.elim ((a.order _ _ u ((mem_range.mp hp).trans_le v)).ne e.symm)
  have u := card_le_card d
  rw [card_image_of_injOn inj,card_range] at u;exact u
end Alight


end NR15.Gate
