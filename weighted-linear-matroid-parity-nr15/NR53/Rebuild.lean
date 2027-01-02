import NR53.Hierarchy

/-! Incidence identities without any valence limit.
A singleton belongs to at most one of the regions strictly below
the site that are its immediate children. -/
set_option autoImplicit false
namespace NR53.Hierarchy
section
open Finset
variable {r e v : ℕ} {D : Prices r e} (H : Hierarchy D v)

theorem disjoint (k : Fin v) : Disjoint (H.base k) (H.kids k) := by
  apply disjoint_left.mpr
  intro i a b
  obtain ⟨hi,hi'⟩ := mem_filter.mp a
  exact H.up_ne (H.child_ne i hi) (hi'.trans (mem_filter.mp b).2.symm)

theorem star_live (k : Fin v) : H.star k ⊆ D.live :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem degree : ∑ k, (H.star k).card = 2*D.live.card := by
  simp only [star,card_union_of_disjoint (H.disjoint _),sum_add_distrib]
  change (∑ k, (piece H.child k D.live).card) +
    (∑ k, (piece (H.up ∘ H.child) k D.live).card) = _
  rw [sum_piece_card,sum_piece_card,two_mul]

theorem positive (count : 1 < D.live.card+1) (k : Fin v) : 0 < (H.star k).card := by
  apply card_pos.mpr
  by_cases h : k = H.root
  · have p : D.live.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := p
    have nr := H.child_ne _ hi
    obtain ⟨x,hx⟩ := H.nonempty (H.child i)
    have t : x ∈ H.area k := by rw [h,H.top]; exact mem_univ _
    have ne : H.owner x ≠ k := by
      intro eq
      have eq' := H.least x _ hx
      rw [eq,h,H.top] at eq'
      exact nr (H.inj (Subset.antisymm (by rw [H.top]; exact subset_univ _)
        (by rw [H.top]; exact eq')))
    obtain ⟨j,hj,_⟩ := H.has_kid t ne
    exact ⟨j,mem_union_right _ hj⟩
  · obtain ⟨i,hi,c⟩ := H.source _ h
    exact ⟨i,mem_union_left _ (mem_filter.mpr ⟨hi,c⟩)⟩

theorem base_incidence (k : Fin v) (x : Fin r) :
    (∑ i ∈ H.base k, ind (D.side i) x) =
      if k = H.root then 0 else ind (H.area k) x := by
  split
  · rename_i eq
    apply sum_eq_zero
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact (H.child_ne i a (b.trans eq)).elim
  · rename_i ne
    obtain ⟨i,hi,u⟩ := H.source _ ne
    rw [sum_eq_single i]
    · rw [← H.below _ hi,u]
    · intro j hj diff
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact (diff (H.names a hi (b.trans u.symm))).elim
    · exact fun h => (h (mem_filter.mpr ⟨hi,u⟩)).elim

theorem kid_incidence (k : Fin v) (x : Fin r) :
    (∑ i ∈ H.kids k, ind (D.side i) x) + (if H.owner x = k then 1 else 0) =
    ind (H.area k) x := by
  by_cases eq : H.owner x = k
  · have a : x ∈ H.area k := by rw [← eq]; exact H.home _
    have z (i) (hi : i ∈ H.kids k) : ind (D.side i) x = 0 :=
      ite_eq_right (fun hx => H.under_kid hi hx eq)
    rw [sum_eq_zero z]
    simp [eq,ind,a]
  rw [ite_eq_right eq,add_zero]
  by_cases hx : x ∈ H.area k
  · obtain ⟨i,hi,t⟩ := H.has_kid hx eq
    rw [sum_eq_single i]
    · simp [ind,hx,t]
    · intro j hj ne
      exact ite_eq_right (fun xj => ne (H.unique_kid hj hi xj t))
    · exact fun a => (a hi).elim
  · rw [ind,ite_eq_right hx]
    exact sum_eq_zero (fun _ hi => ite_eq_right (fun t => hx ((H.kid_sub hi).1 t)))

def incidence (k : Fin v) (x : Fin r) := ∑ i ∈ H.star k, ind (D.side i) x

theorem balance (k : Fin v) (x : Fin r) :
    H.incidence k x + (if H.owner x = k then 1 else 0) =
      if k = H.root then 1 else 2*ind (H.area k) x := by
  rw [incidence,star,sum_union (H.disjoint k),H.base_incidence,add_assoc,H.kid_incidence]
  split
  · rename_i eq
    simp [eq,H.top,ind]
  · rw [two_mul]

end

/-! Two-coloring by the number of strict superregions.
The parity invariant at a site follows by counting incident cuts. -/
section
open Finset Locations

section
variable {r e v : ℕ} {D : Prices r e} (H : Hierarchy D v)

theorem shade_flip {k : Fin v} (a : k ≠ H.root) :
    H.shade k ≠ H.shade (H.up k) := by
  have eq : H.supers k = insert (H.up k) (H.supers (H.up k)) := by
    ext l
    simp only [supers,mem_insert,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      by_cases ne : l = H.up k
      · exact Or.inl ne
      · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr
          ⟨H.near _ a _ h,fun t => ne (H.inj t.symm)⟩)
    · rintro (rfl|sl)
      · exact H.strict _ a
      · exact ssubset_trans (H.strict _ a) sl
  have no : H.up k ∉ H.supers (H.up k) := by simp [supers]
  unfold shade
  rw [eq,card_insert_of_notMem no]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem proper (k l : Fin v) (c : H.shade k = H.shade l) (d : k ≠ l) :
    Disjoint (H.star k) (H.star l) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b <;>
    obtain ⟨ha,ua⟩ := mem_filter.mp a <;> obtain ⟨hb,ub⟩ := mem_filter.mp b
  · exact d (ua.symm.trans ub)
  · apply H.shade_flip (H.child_ne i ha)
    rw [ub,ua]
    exact c
  · apply H.shade_flip (H.child_ne i ha)
    rw [ua,ub]
    exact c.symm
  · exact d (ua.symm.trans ub)

theorem paths : H.loc.Paths D := by
  intro x y k
  have t : Even ((H.loc.crossings D x y k : ℤ) - ((H.incidence k x:ℤ) + H.incidence k y)) := by
    change Even ((((H.star k).filter (sep D x y)).card:ℤ) - _)
    rw [card_filter]
    simp only [incidence,Nat.cast_sum,← sum_add_distrib,← sum_sub_distrib]
    apply even_sum
    intro i _
    by_cases a : x ∈ D.side i <;> by_cases b : y ∈ D.side i <;>
      simp [ind,sep,a,b,even_iff_two_dvd]
  have a := H.balance k x
  have b := H.balance k y
  rw [even_iff_two_dvd] at t ⊢
  dsimp only [endpointAt,loc] at t ⊢
  split_ifs at a b ⊢ <;> omega

theorem fits : H.loc.Fits D where
  same x y eq i hi := by
    have h : i ∈ D.live := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hi⟩
    rw [← H.below i h]
    change H.owner x = H.owner y at eq
    constructor
    · intro m
      apply H.least x _ m
      rw [eq]
      exact H.home _
    · intro m
      apply H.least y _ m
      rw [← eq]
      exact H.home _
  positive k _ hi := (mem_filter.mp (H.star_live k hi)).2
  separate x y ne := by
    have t := H.paths x y (H.loc.site x)
    have h : (H.loc.star (H.loc.site x)).filter (sep D x y) ≠ ∅ := by
      intro h
      simp [crossings,h,endpointAt,Ne.symm ne,even_iff_two_dvd] at t
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact ⟨i,mem_filter.mp hi⟩
  proper := H.proper

end

/-! Recover all selection hypotheses from odd laminar cuts,
after parallel cuts have been combined. -/
section
variable {r e v : ℕ} {D : Prices r e} {S : Selection r} (H : Hierarchy D v)

theorem sum_incidence (k : Fin v) (S : Selection r) :
    (∑ x ∈ S, H.incidence k x) = ∑ i ∈ H.star k, (S ∩ D.side i).card := by
  unfold incidence
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← filter_mem_eq_inter,card_filter]
  rfl

theorem parity (odd : D.oddSides S) (ev : S.card % 2 = 0) (k : Fin v) :
    (H.star k).card % 2 = (piece H.owner k S).card % 2 := by
  have a := sum_congr (show S = S from rfl) (fun x _ => H.balance k x)
  rw [sum_add_distrib,H.sum_incidence,← card_filter] at a
  change _ + (piece H.owner k S).card = _ at a
  have b : Even ((∑ i ∈ H.star k, ((S ∩ D.side i).card:ℤ)) - (H.star k).card) := by
    have eq : ((H.star k).card : ℤ) = ∑ _ ∈ H.star k, (1 : ℤ) := by simp
    rw [eq,← sum_sub_distrib]
    apply even_sum
    intro i hi
    have t := odd i (Nat.ne_of_gt (mem_filter.mp (H.star_live k hi)).2)
    unfold Prices.parity at t
    rw [even_iff_two_dvd]
    omega
  rw [← Nat.cast_sum,even_iff_two_dvd] at b
  by_cases root : k = H.root
  · simp only [ite_eq_left root,sum_const,smul_eq_mul,mul_one] at a
    omega
  · simp only [ite_eq_right root,← mul_sum] at a
    omega

theorem reduced (odd : D.oddSides S) (simple : D.Simple S)
    (ev : S.card % 2 = 0) (pos : 0 < S.card) (n : D.live.card+1 = v) :
    (H.loc.nodes S).Reduced S.card where
  active := pos
  mass := sum_piece_card _ _
  degree := by
    change (∑ k, (H.star k).card)+2 = _
    rw [H.degree]
    omega
  positive := fun z => H.positive (by omega)
  parity := H.parity odd ev
  short k := by
    change (H.star k).card ≤ 2 → (H.star k).card ≤ (piece H.owner k S).card
    intro small
    have eq := H.parity odd ev k
    by_contra lt
    have zero : (piece H.owner k S).card = 0 := by omega
    obtain ⟨i,j,d,two⟩ := card_eq_two.mp (show (H.star k).card = 2 by omega)
    have hi : i ∈ H.star k := by simp [two]
    have hj : j ∈ H.star k := by simp [two]
    have off (x) (hx : x ∈ S) : H.loc.site x ≠ k :=
      fun h => (notMem_empty x) (card_eq_zero.mp zero ▸
        (show x ∈ piece H.owner k S from mem_piece.mpr ⟨hx,h⟩))
    exact d (simple i (H.star_live k hi) j (H.star_live k hj)
      (fun x hx y hy => H.paths.parallel d (k := k) two (off x hx) (off y hy)))

theorem rebuild (nest : D.Nested) (odd : D.oddSides S) (simple : D.Simple S)
    (ev : S.card % 2 = 0) (pos : 0 < S.card) :
    ∃ G : Locations r e (D.live.card+1),
      G.Fits D ∧ G.Paths D ∧ (G.nodes S).Reduced S.card := by
  obtain ⟨R⟩ := Regions.build nest odd simple ev pos
  obtain ⟨H⟩ := of_regions R
  exact ⟨H.loc,H.fits,H.paths,H.reduced odd simple ev pos rfl⟩

end

end

end NR53.Hierarchy
