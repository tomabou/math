import NR53.NeedleIndices
import NR53.NeedleTree

/-! Breakpoints for maximal runs of a common passive update or of no update. Every active change is made a singleton. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Alarm.Segments
open Finset Classical Phys.Uncut.Timeline.Track
variable {n i j k d t m : ℕ} {f g : Mem ℤ} {p q : ℤ × ℤ} {E : Finset ℕ} {u : Mem ℕ}

def action (r s : ℤ) : ℤ × ℤ := if r = s then (0,0) else (r,s)

def change (f g : Mem ℤ) (j : ℕ) := action (f j) (g j)
def passive (p : ℤ × ℤ) := p.1 ≠ -1 ∧ p.2 ≠ -1

def cuts (n : ℕ) (f g : Mem ℤ) :=
  (Finset.range n).filter fun i => i = 0 ∨
    change f g i ≠ change f g (i-1) ∨ ¬passive (change f g i)

theorem bounded : (cuts n f g).card ≤ n :=
  (card_filter_le ..).trans (card_range _).le

theorem flat (e : ∀ i < n, f i = g i) : (cuts n f g).card ≤ 1 := by
  apply card_le_one.mpr
  have a (i) (t : i ∈ cuts n f g) : i = 0 := by
    obtain ⟨u,v⟩ := mem_filter.mp t
    have l := mem_range.mp u
    simpa [change,action,passive,e _ l,e (i-1) (by omega)] using v
  exact fun _ h _ z => (a _ h).trans (a _ z).symm

structure Controlled (n : ℕ) (f g : Mem ℤ) (u : Mem ℕ) (m : ℕ) (E : Finset ℕ) : Prop where
  inc : ∀ i j, i ≤ j → j < n → u i ≤ u j
  limit : ∀ i < n, u i ≤ m
  safe : ∀ i < n, i ∉ E → passive (change f g i)
  same : ∀ i < n, ∀ j < n, i ∉ E → j ∉ E → u i = u j → change f g i = change f g j

theorem Controlled.bound (a : Controlled n f g u m E) :
    (cuts n f g).card ≤ m+1+2*E.card := by
  let S := (Finset.range n).filter fun i => i = 0 ∨ u (i-1) < u i
  have strict (i j) (h : i < j) (b : j ∈ S) : u i < u j := by
    obtain ⟨r,t⟩ := mem_filter.mp b
    have q := mem_range.mp r
    exact (a.inc i (j-1) (by omega) (by omega)).trans_lt (t.resolve_left (by omega))
  have y : S.card ≤ m+1 := by
    have c : S.image u ⊆ Finset.range (m+1) := by
      intro i h
      obtain ⟨j,l,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.lt_succ_of_le (a.limit _ (mem_range.mp (mem_filter.mp l).1)))
    have p : Set.InjOn u ↑S := by
      intro i h j l e
      rcases lt_trichotomy i j with v|v|v
      · exact ((strict _ _ v l).ne e).elim
      · exact v
      exact ((strict _ _ v h).ne e.symm).elim
    have t := card_le_card c
    rwa [card_image_of_injOn p,card_range] at t
  have h : cuts n f g ⊆ S ∪ (E ∪ E.image Nat.succ) := by
    intro i l
    obtain ⟨r,q⟩ := mem_filter.mp l
    have w := mem_range.mp r
    by_contra z
    simp only [mem_union,not_or] at z
    have v : i ≠ 0 := fun h => z.1 (mem_filter.mpr ⟨r,.inl h⟩)
    have t : i-1 ∉ E := fun h => z.2.2 (mem_image.mpr ⟨_,h,by omega⟩)
    have b := a.inc (i-1) i (by omega) w
    have e := lt_or_eq_of_le b
    rcases e with p|p
    · exact z.1 (mem_filter.mpr ⟨r,.inr p⟩)
    exact ((q.resolve_left v).resolve_right (not_not.mpr (a.safe i w z.2.1)))
      (a.same _ w (i-1) (by omega) z.2.1 t p.symm)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add y
    ((card_union_le ..).trans (by rw [two_mul];exact Nat.add_le_add le_rfl card_image_le))))

/-! Consecutive starts partition the whole side, including the empty side. Changes involving an active rate occupy one slot each. -/
def edge (n : ℕ) (f g : Mem ℤ) := pointAt (cuts n f g) n

theorem edge_first : edge n f g 0 = 0 := by
  by_cases h : n = 0
  · subst n;simp [edge,cuts,pointAt]
  have z : 0 ∈ cuts n f g := mem_filter.mpr ⟨mem_range.mpr (Nat.pos_of_ne_zero h),.inl rfl⟩
  obtain ⟨j,t,q⟩ := point_present n z
  rcases Nat.eq_zero_or_pos j with y|y
  · subst j;exact q
  have := point_strict n y t
  omega

theorem edge_end : edge n f g (cuts n f g).card = n := point_last ..

theorem edge_small (a : j < (cuts n f g).card) : edge n f g j < n :=
  mem_range.mp (mem_filter.mp (point_mem n a)).1

theorem edge_le (n : ℕ) (f g : Mem ℤ) (j : ℕ) : edge n f g j ≤ n := by
  by_cases y : j < (cuts n f g).card
  · exact (edge_small y).le
  rw [edge,pointAt,dite_eq_right y]

theorem edge_next (b : j < (cuts n f g).card) : edge n f g j < edge n f g (j+1) := by
  by_cases y : j+1 < (cuts n f g).card
  · exact point_strict n (Nat.lt_succ_self _) y
  rw [show j+1 = (cuts n f g).card by omega,edge_end]
  exact edge_small b

theorem no_cut (b : j < (cuts n f g).card) (a : edge n f g j < i)
    (z : i < edge n f g (j+1)) : i ∉ cuts n f g := by
  intro u
  obtain ⟨k,h,rfl⟩ := point_present n u
  unfold edge at a z
  have w : j < k := by
    rcases lt_trichotomy j k with e|e|e
    · exact e
    · subst k;omega
    have := point_strict n e b
    omega
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ k from w) with e|e
  · rw [e] at z;omega
  exact z.not_ge (point_strict n e h).le

theorem inside (b : j < (cuts n f g).card) (a : edge n f g j ≤ i)
    (z : i < edge n f g (j+1)) :
    change f g i = change f g (edge n f g j) := by
  induction i,a using Nat.le_induction with
  | base => rfl
  | succ i h ih =>
    have u := no_cut b (by omega : edge n f g j < i+1) z
    have l := z.trans_le (edge_le ..)
    have g₁ : change f g (i+1) = change f g i :=
      by_contra fun t => u (mem_filter.mpr ⟨mem_range.mpr l,.inr (.inl t)⟩)
    exact g₁.trans (ih (by omega))

theorem singleton (b : j < (cuts n f g).card)
    (u : ¬passive (change f g (edge n f g j))) :
    edge n f g (j+1) = edge n f g j+1 := by
  have y := edge_next b
  by_contra e
  have t : edge n f g j+1 < edge n f g (j+1) := by omega
  apply no_cut b (Nat.lt_succ_self _) t
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (t.trans_le (edge_le ..)),.inr (.inr ?_)⟩
  rw [inside b (Nat.le_succ _) t]
  exact u

end NR53.Alarm.Segments
