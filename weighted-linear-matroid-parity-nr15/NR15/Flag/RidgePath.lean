import NR15.Flag.RidgeSpan
/-! Each component at a fixed rank forms a path; its maximal
element is unique. Height rather than actual pile depth is used. -/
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

theorem line.under (u : line p q r) : under p q r :=
  ⟨(depth p q).trans (by rw [u.1.1]; omega),u.2,u.1.sub⟩

theorem under.self (p : Level.Sound n x) (q : Slot x) : under p q q :=
  ⟨le_rfl,rfl,Subset.rfl⟩

theorem under.trans (u : under p q r) (v : under p r s) : under p q s :=
  ⟨u.1.trans v.1,u.2.1.trans v.2.1,v.2.2.trans u.2.2⟩

theorem under.antisymm (u : under p q r) (v : under p r q) : q = r :=
  same_slot (u.2.2 (home p r)) (home p r) u.1 (v.1.trans (depth p q))

theorem under.equal (u : under p q r) (v : top r ≤ top q) : q = r :=
  same_slot (u.2.2 (home p r)) (home p r) u.1 (v.trans (depth p q))

theorem under.inter (u : under p q r) (v : under p q s) :
    ∃ i, i ∈ Body p r ∧ i ∈ Body p s := by
  by_contra! h
  have d : Disjoint (Body p r) (Body p s) := disjoint_left.mpr (fun i => h i)
  have k := card_le_card (union_subset u.2.2 v.2.2)
  rw [card_union_of_disjoint d] at k
  have y := lev_pos p r
  have z := lev_pos p s
  rw [← (same_rank u.2.2 u.2.1).1] at y
  rw [← (same_rank v.2.2 v.2.1).1] at z
  have j := lev_more p q
  omega

theorem under.total (u : under p q r) (v : under p q s) (w : top r ≤ top s) :
    under p r s := by
  obtain ⟨_,a,b⟩ := u.inter v
  exact of_inter a b (u.2.1.symm.trans v.2.1) w

@[simp] theorem mem_cone : r ∈ cone p q ↔ under p q r := by simp [cone]

theorem head (p : Level.Sound n x) (q : Slot x) :
    ∃! r, root p r ∧ under p r q := by
  let t := univ.filter fun r => under p r q
  obtain ⟨r,e,w⟩ := exists_min_image t top ⟨q,mem_filter.mpr ⟨mem_univ _,.self _ _⟩⟩
  have z := (mem_filter.mp e).2
  have f : root p r := by
    rintro ⟨s,a⟩
    have k := w s (mem_filter.mpr ⟨mem_univ _,a.under.trans z⟩)
    have := depth p s
    have := a.1.1
    omega
  refine ⟨r,⟨f,z⟩,?_⟩
  rintro s ⟨l,u⟩
  have i := home p q
  have a := z.2.2 i
  have b := u.2.2 i
  have c := z.2.1.trans u.2.1.symm
  exact (branches a b l c).antisymm (branches b a f c.symm)

theorem tail_entry (p : Level.Sound n x) (q : Slot x) :
    ∃ i, ∀ r ∈ cone p q, i ∈ Body p r := by
  obtain ⟨r,e,w⟩ := exists_max_image (cone p q) top
    ⟨q,mem_cone.mpr (.self _ _)⟩
  exact ⟨_,fun s v => ((mem_cone.mp v).total (mem_cone.mp e) (w s v)).2.2 (home p r)⟩

theorem short (u : Ordered.Growing n x 0) (v : tall N R h H n x) (w : 0 < N)
    (p : Level.Sound n x) (q : Slot x) : #(cone p q) ≤ span H h := by
  obtain ⟨i,e⟩ := tail_entry p q
  exact le_trans (card_le_card (fun r a => mem_filter.mpr ⟨mem_univ _,e r a⟩)) (few u v w p i)

end NR15.Flag.Aux.Ridge

