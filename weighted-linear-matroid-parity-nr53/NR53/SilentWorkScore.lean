import NR53.DelayedDrop
import NR53.DelayedChain

/-! Count each live hub once and count permissions only within the current zone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Delayed
open Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}
  {A B : Set I} {P : I → Prop} {m n t r : ℕ}
  {u v w : Desk F H I}

def countIf (p : I → Prop) := #(univ.filter p)

theorem inc_count {p q : I → Prop} (h : ∀ i, p i → q i) :
    countIf p ≤ countIf q :=
  card_le_card fun i l => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp l).2⟩

theorem new_count {p q : I → Prop} (h : ∀ i, p i → q i) (e : ¬p j) (t : q j) :
    countIf p < countIf q :=
  card_lt_card ⟨fun i l => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp l).2⟩,
    fun s => e (mem_filter.mp (s (mem_filter.mpr ⟨mem_univ j,t⟩))).2⟩

def liveHead (R : Hubs D H) (u : Desk F H I) (i : I) :=
  R.hub (R.ofAxis i) = i ∧ (u.M (R.ofAxis i)).live

def available (R : Hubs D H) (A : Set I) (u : Desk F H I) (i : I) :=
  i ∈ A ∧ R.permits u.M i

def localCount (R : Hubs D H) (A : Set I) (u : Desk F H I) :=
  countIf (liveHead R u) + countIf (available R A u) + countIf u.L.used

theorem Good.moreLocal (b : Good E A P u) (d : Move R A P u v) :
    localCount R A u < localCount R A v := by
  have l (j) (h : liveHead R u j) : liveHead R v j := ⟨h.1,b.live d _ h.2⟩
  have p (j) (h : available R A u j) : available R A v j := ⟨h.1,b.permits d _ h.2⟩
  have m := d.used
  unfold localCount
  cases d with
  | @wake i t x _ _ c q =>
    have a : ¬liveHead R u (R.hub (R.ofAxis i)) := by
      intro h
      apply c
      simpa only [R.own] using h.2
    have v : liveHead R (u.wakeAt R i t x) (R.hub (R.ofAxis i)) := by
      simp only [liveHead,R.own,Desk.wakeAt,wake_here]
      exact ⟨trivial,b.frame.pos q.issued⟩
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_of_lt_of_le (new_count l a v) (inc_count p)) (inc_count m)
  | @rise i j _ w _ _ h e =>
    have t := new_count p (j := (u.M (R.ofAxis i)).pin)
      (fun a => b.frame.passive _ a.2) ⟨(b.zone.pin _ w.1).1,b.frame.release h e⟩
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_of_le_of_lt (inc_count l) t) (inc_count m)
  | issue _ _ c _ _ =>
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add (inc_count l) (inc_count p))
      (new_count m c (Or.inl rfl))

/-! The cost of a chain is paid by new permissions, first visits and actual posts. -/
theorem Chain.local_progress (d : Chain R A P u v r) (b : Good E A P u) :
    r + localCount R A u ≤ localCount R A v := by
  induction d with
  | nil => simp
  | step h e ih =>
    have g := (h.good b).moreLocal e
    omega

theorem Chain.preserves_wide (d : Chain R A P u v r) (b : Good E A P u)
    (h : (u.M k).wide) : (v.M k).wide := by
  induction d with
  | nil => exact h
  | step f d ih =>
    cases d with
    | wake _ _ c _ =>
      simp only [Desk.wakeAt,wake_live c ((f.good b).frame.touched _ ih)]
      exact ih
    | rise =>
      simp only [Desk.pullAt,pull,Hubs.merge]
      split
      · trivial
      · exact ih
    | issue =>
      simp only [Desk.addAt,finish]
      split
      · rw [Hubs.merge];split
        · trivial
        · exact ih
      · exact ih

theorem Good.inArea (b : Good E A P u) (h : u.L.used i) : i ∈ A := by
  by_contra e
  exact one_ne_zero ((b.frame.sparse.lead h).symm.trans (b.zone.inside _ h _ e))

theorem Chain.counted_done (d : Chain R A P u v r) (b : Good E A P u)
    (s : v.Done R A) :
    r + countIf (liveHead R u) + 2 * countIf u.L.used ≤
      countIf (liveHead R v) + 2 * countIf v.L.used := by
  have i : countIf u.L.used ≤ countIf (available R A u) :=
    inc_count fun j a => ⟨b.inArea a,b.frame.permits _ a⟩
  have o : countIf (available R A v) ≤ countIf v.L.used :=
    inc_count fun j a => s.1 _ a.1 a.2
  have t := d.local_progress b
  unfold localCount at t
  omega

end NR53.Skew.Hubs.Delayed
