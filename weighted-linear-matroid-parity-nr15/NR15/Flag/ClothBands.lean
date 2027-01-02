import NR15.Flag.CoastMass
import NR15.Flag.BayTime
import NR15.Flag.SlotQuota

/-! Geometric row and probe budgets for the two colours of a chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x} {c : Bool}
open NR15.Flag.Ordered


def rows (p : Level.Sound n x) (q : Slot x) (c : Bool) :=
  #(Bottom.shade x (Body p q) c)
def fringe (p : Level.Sound n x) (q : Slot x) (c : Bool) :=
  Bottom.shade x (Light p q) c
def piece (p : Level.Sound n x) (q : Slot x) (c : Bool) :=
  #(fringe p q c)+2

theorem dark_rows (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    dark p q ≤ rows p q c := by
  cases c
  · exact card_le_card (filter_subset _ _)
  exact le_rfl

theorem rows_pos (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    0 < rows p q c := (positive p q).trans_le (dark_rows p q c)

theorem under.monotone (u : under p q r) : rows p r c ≤ rows p q c := by
  cases c
  · exact card_le_card u.2.2
  exact within_dark u.2.2

theorem slot_rows (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    pos p q + 1 ≤ 4*rows p q c := by
  obtain ⟨i,e⟩ := tail_entry p q
  have r := positive p q
  have u := dark_rows p q c
  rw [← count]
  refine le_trans (card_le_card ?_) ((low p i (dark p q)).trans (by omega))
  intro k a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e k a⟩,within_dark (mem_cone.mp a).2.2⟩

theorem thin : fringe p q c ⊆ Light p q := by
  cases c
  · exact Subset.rfl
  exact filter_subset _ _

theorem sparse : fringe p q c ⊆ Bottom.shade x (Body p q) c := by
  have u : Light p q ⊆ Body p q := filter_subset _ _
  cases c
  · exact u
  exact filter_subset_filter _ u

theorem thin_disjoint (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    Set.PairwiseDisjoint (↑(range (pos p q+1)) : Set ℕ) (fun i => fringe p (cell p q i) c) := by
  intro i h j k t
  have u := current (Nat.le_of_lt_succ (mem_range.mp h))
  have v := current (Nat.le_of_lt_succ (mem_range.mp k))
  have a := (same_rank u.1.2.2 u.1.2.1).1
  have b := (same_rank v.1.2.2 v.1.2.1).1
  refine disjoint_left.mpr (fun _ l r => t ?_)
  have e := light_unique (thin l) (thin r) (a.symm.trans b)
  exact u.2.symm.trans ((congrArg (pos p) e).trans v.2)

theorem thin_total (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    ∑ i ∈ range (pos p q+1), #(fringe p (cell p q i) c) ≤ rows p q c := by
  rw [← card_biUnion (thin_disjoint p q c)]
  apply card_le_card
  intro i h
  obtain ⟨k,l,g⟩ := mem_biUnion.mp h
  have a := (current (Nat.le_of_lt_succ (mem_range.mp l))).1.2.2
  cases c
  · exact a (sparse g)
  exact filter_subset_filter _ a (sparse g)

theorem pieces (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    ∑ i ∈ range (pos p q+1), piece p (cell p q i) c ≤ 9*rows p q c := by
  unfold piece
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have := thin_total p q c
  have := slot_rows p q c
  omega

theorem rows_high (p : Level.Sound n x) (q : Slot x) :
    rows p q true < 2^shade p q*2 ∧ rows p q false < 2^lev p q*2 := by
  refine ⟨dark_high p q,?_⟩
  rw [← pow_succ]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two _

end NR15.Flag.Aux.Ridge

