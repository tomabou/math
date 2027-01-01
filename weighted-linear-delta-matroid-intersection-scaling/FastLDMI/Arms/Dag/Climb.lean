import FastLDMI.Arms.Dag.Choice

/-! # Selecting the last nonzero edge repeatedly -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [LinearOrder I] [Field K]
    {M : I → Col I K} {x y : Col I K} {s t w : Finset I} {i j : I}

def High (s : Finset I) (x : Col I K) (i : I) :=
  i ∈ s ∧ x.r i ≠ 0 ∧ ∀ j ∈ s, x.r j ≠ 0 → j ≤ i

def Low (x : Col I K) (i : I) := ∀ j, x.r j ≠ 0 → j < i

inductive Track (M : I → Col I K) (s : Finset I) : Col I K → Finset I → Prop
  | stop {x} : Track M s x ∅
  | step {x i t} : i ∈ s → x.r i ≠ 0 → Top t i → Track M s (M i) t →
      Track M s x (insert i t)

inductive Climb (M : I → Col I K) (s : Finset I) : Col I K → Finset I → Prop
  | stop {x} : (∀ i ∈ s, x.r i = 0) → Climb M s x ∅
  | step {x i t} : High s x i → Climb M s (M i) t → Climb M s x (insert i t)

theorem Ordered.low (o : Ordered M) (i : I) : Low (M i) i :=
  fun _ e => lt_of_not_ge (fun h => e (o _ _ h))

theorem Track.top (m : Track M s x t) (l : Low x i) : Top t i := by
  cases m with
  | stop => simp [Top]
  | @step _ j _ _ k a _ =>
    intro u n
    rcases mem_insert.mp n with p|p
    · rw [p];exact l _ k
    exact (a _ p).trans (l _ k)

theorem Track.sub (m : Track M s x t) : t ⊆ s := by
  induction m with
  | stop => exact empty_subset _
  | step k _ _ _ ih => exact insert_subset k ih

theorem Climb.track (o : Ordered M) (g : Climb M s x t) : Track M s x t := by
  induction g with
  | stop => exact .stop
  | step h _ ih => exact .step h.1 h.2.1 (ih.top (o.low _)) ih

theorem Climb.best (o : Ordered M) (g : Climb M s x t) (m : Track M s x w) :
    Beats t w := by
  induction g generalizing w with
  | stop e =>
    cases m with
    | stop => exact Beats.refl _
    | step p q _ _ => exact (q (e _ p)).elim
  | @step x i t h g ih =>
    cases m with
    | stop => exact Beats.sub (empty_subset _)
    | @step _ j _ p q u v =>
      rcases (h.2.2 _ p q).eq_or_lt with rfl|z
      · exact (ih v).add ((g.track o).top (o.low _)).out
      apply Beats.latest
      intro r k
      rcases mem_insert.mp k with n|n
      · rw [n];exact z
      exact (u _ n).trans z

theorem choose_high (s : Finset I) (x : Col I K) :
    (∀ i ∈ s, x.r i = 0) ∨ ∃ i, High s x i := by
  classical
  by_cases n : ∃ i ∈ s, x.r i ≠ 0
  · let t := s.filter (fun i => x.r i ≠ 0)
    have m : t.Nonempty := by
      obtain ⟨i,k,e⟩ := n;exact ⟨i,mem_filter.mpr ⟨k,e⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp (max'_mem t m)
    exact Or.inr ⟨_,a,b,fun j y v => le_max' _ _ (mem_filter.mpr ⟨y,v⟩)⟩
  push Not at n; exact Or.inl n

theorem climb (o : Ordered M) (s : Finset I) (x : Col I K) :
    ∃ t, Climb M s x t := by
  classical
  suffices ∀ a : Finset I, ∀ z : Col I K, (∀ i ∈ s, z.r i ≠ 0 → ∀ j ∈ s, j ≤ i → j ∈ a) →
      ∃ t, Climb M s z t from this s x (fun _ _ _ _ n _ => n)
  intro a
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    intro z b
    rcases choose_high s z with n|⟨i,g⟩
    · exact ⟨_,.stop n⟩
    have k := b _ g.1 g.2.1 _ g.1 le_rfl
    obtain ⟨t,v⟩ := ih (a.erase i) (erase_ssubset k) (M i) (fun j _ p v m l => by
      have z := l.trans_lt (o.low i j p)
      exact mem_erase.mpr ⟨z.ne,b _ g.1 g.2.1 v m z.le⟩)
    exact ⟨_,.step g v⟩

end FastLDMI.Arms.Dag
