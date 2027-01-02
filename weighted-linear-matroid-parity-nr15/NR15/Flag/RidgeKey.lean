import NR15.Flag.AuxNode
import NR15.Tier.FoldLight
/-! The rank used here increases at a doubling of either total
width or black width. A tie forces both widths into their bands. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

def dark (p : Level.Sound n x) (q : Slot x) := #(NR15.Tier.Fold.black x (Body p q))
def shade (p : Level.Sound n x) (q : Slot x) := Nat.log 2 (dark p q)
def rank (p : Level.Sound n x) (q : Slot x) := lev p q + shade p q
def line (p : Level.Sound n x) (q r : Slot x) := Child p q r ∧ rank p q = rank p r
def root (p : Level.Sound n x) (q : Slot x) := ¬∃ r, line p r q
def under (p : Level.Sound n x) (q r : Slot x) :=
  top q ≤ top r ∧ rank p q = rank p r ∧ Body p r ⊆ Body p q
def cone (p : Level.Sound n x) (q : Slot x) := univ.filter (under p q)
def height (p : Level.Sound n x) (i : Fin n) := univ.filter fun q => i ∈ Body p q

theorem within_dark (u : Body p r ⊆ Body p q) : dark p r ≤ dark p q :=
  card_le_card (filter_subset_filter _ u)

theorem within_rank (u : Body p r ⊆ Body p q) : rank p r ≤ rank p q :=
  Nat.add_le_add (Nat.log_mono_right (card_le_card u)) (Nat.log_mono_right (within_dark u))

theorem same_rank (u : Body p r ⊆ Body p q) (v : rank p q = rank p r) :
    lev p q = lev p r ∧ shade p q = shade p r := by
  have a : lev p r ≤ lev p q := Nat.log_mono_right (card_le_card u)
  have b : shade p r ≤ shade p q := Nat.log_mono_right (within_dark u)
  unfold rank at v
  omega

theorem same_child (u : line p q r) : Heavy p q r := ⟨u.1,(same_rank u.1.sub u.2).1⟩

theorem step (u : under p q r) (v : q ≠ r) :
    ∃ s, line p q s ∧ under p s r := by
  have w := home p r
  have t : top q < top r := lt_of_le_of_ne u.1
    (fun e => v (same_slot (u.2.2 w) w u.1 (e.ge.trans (depth p q))))
  obtain ⟨s,a,b⟩ := chain (u.2.2 w) w t (same_rank u.2.2 u.2.1).1
  have e := le_antisymm (u.2.1.trans_le (within_rank b)) (within_rank a.1.sub)
  exact ⟨s,⟨a.1,e⟩,a.1.1.trans_le (core_hit (u.2.2 w) w t).1,e.symm.trans u.2.1,b⟩

theorem of_inter (u : i ∈ Body p q) (v : i ∈ Body p r) (e : rank p q = rank p r)
    (w : top q ≤ top r) : under p q r := by
  refine ⟨w,e,?_⟩
  rcases lt_or_eq_of_le w with h|h
  · exact (core_hit u v h).2.trans (shrink p q)
  rw [same_slot u v w (h.ge.trans (depth p q))]

theorem branches (u : i ∈ Body p q) (v : i ∈ Body p r) (w : root p r)
    (e : rank p q = rank p r) : under p r q := by
  apply of_inter v u e.symm
  by_contra! h
  have z : q ≠ r := fun g => h.ne (congrArg top g)
  suffices ∀ q : Slot x, under p q r → q ≠ r → False from this _ (of_inter u v e h.le) z
  clear z h u e
  intro q
  induction q using WellFounded.induction
      (measure (fun q : Slot x => top r-top q)).wf with
  | h q ih =>
    intro a b
    obtain ⟨s,d,f⟩ := step a b
    by_cases h : s = r
    · exact w ⟨q,h ▸ d⟩
    apply ih s _ f h
    change top r - top s < top r - top q
    have := depth p q
    have := d.1.1
    have := f.1
    omega

end NR15.Flag.Aux.Ridge

