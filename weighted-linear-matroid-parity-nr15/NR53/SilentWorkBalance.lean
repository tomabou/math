import NR53.SilentWorkScore

/-! A newly visited head pays once, either by a new post or by a transition to the wide state. -/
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

def unexpanded (R : Hubs D H) (p : I → Prop) (u : Desk F H I) (i : I) :=
  ¬p i ∧ ¬(u.M (R.ofAxis i)).wide

private theorem indicator_balance {a b c d e f : Prop}
    (u : c → d) (q : f → e) (v : b → ¬a → ¬c ∧ (d ∨ (e ∧ ¬f))) :
    (if b then 1 else 0) + (if c then 1 else 0) + (if f then 1 else 0) ≤
      (if a then 1 else 0) + (if d then 1 else 0) + (if e then 1 else 0) := by
  by_cases h : b ∧ ¬a
  · obtain ⟨x,y|⟨y,z⟩⟩ := v h.1 h.2
    · simp only [ite_eq_left h.1,ite_eq_right h.2,ite_eq_right x,ite_eq_left y]
      split_ifs <;> grind
    simp [h.1,h.2,x,y,z]
  have t : ∀ {x y : Prop}, (x → y) → (if x then 1 else 0) ≤ (if y then 1 else 0) := by
    intro x y g
    split_ifs <;> grind
  exact Nat.add_le_add (Nat.add_le_add (t (fun x => by_contra fun y => h ⟨x,y⟩)) (t u)) (t q)

theorem Chain.head_cover {p : I → Prop} (d : Chain R A P u v r) (b : Good E A P u)
    (s : v.Done R A) (e : ∀ i, p i → (v.M (R.ofAxis i)).wide → (u.M (R.ofAxis i)).wide) :
    countIf (liveHead R v) + countIf u.L.used + countIf (unexpanded R p v) ≤
      countIf (liveHead R u) + countIf v.L.used + countIf (unexpanded R p u) := by
  simp only [countIf,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply indicator_balance (fun a => (d.kept a).1)
      (fun a => ⟨a.1,mt (d.preserves_wide b) a.2⟩)
  intro w f
  have l : ¬(u.M (R.ofAxis i)).live := fun g => f ⟨w.1,g⟩
  have n := mt (b.frame.touched _) l
  refine ⟨fun h => l (b.frame.permits _ h).1,?_⟩
  by_cases h : (v.M (R.ofAxis i)).wide
  · exact .inr ⟨⟨fun a => n (e _ a h),n⟩,fun a => a.2 h⟩
  have m := (d.good b).zone.hub _ w.2
  rw [w.1] at m
  exact .inl (s.1 _ m ⟨w.2,by rw [ite_eq_right h];exact w.1.symm⟩)

theorem Chain.post_bound {p : I → Prop} (d : Chain R A P u v r) (b : Good E A P u)
    (s : v.Done R A) (e : ∀ i, p i → (v.M (R.ofAxis i)).wide → (u.M (R.ofAxis i)).wide) :
    r + 3 * countIf u.L.used + countIf (unexpanded R p v) ≤
      3 * countIf v.L.used + countIf (unexpanded R p u) := by
  have t := d.counted_done b s
  have l := d.head_cover b s e
  omega

end NR53.Skew.Hubs.Delayed
