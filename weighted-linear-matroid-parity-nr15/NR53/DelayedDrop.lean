import NR53.DelayedZone
import NR53.DelayedGood

/-! A linear potential in the number of axes. A forced merge releases the former passive coordinate as a permanently permitted candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
variable {u v w : Desk F H I} {r : ℕ}

def missing (p : I → Prop) := (univ.filter (fun i => ¬p i)).card

theorem missing_le {p q : I → Prop} (h : ∀ i, p i → q i) : missing q ≤ missing p :=
  card_le_card (fun i l => mem_filter.mpr ⟨mem_univ i,mt (h i) (mem_filter.mp l).2⟩)

theorem missing_lt {p q : I → Prop} (h : ∀ i, p i → q i) (e : ¬p j) (t : q j) :
    missing q < missing p :=
  card_lt_card ⟨fun i l => mem_filter.mpr ⟨mem_univ i,mt (h i) (mem_filter.mp l).2⟩,
    fun u => (mem_filter.mp (u (mem_filter.mpr ⟨mem_univ j,e⟩))).2 t⟩

def due (R : Hubs D H) (u : Desk F H I) :=
  missing (fun i => (u.M (R.ofAxis i)).live) + missing (R.permits u.M) + missing u.L.used

theorem due_le (R : Hubs D H) (u : Desk F H I) : due R u ≤ 3 * Fintype.card I := by
  have a (p : I → Prop) : missing p ≤ Fintype.card I := card_le_univ _
  exact (Nat.add_le_add (Nat.add_le_add (a _) (a _)) (a _)).trans (by omega)

theorem Frame.release (b : Frame E M L σ)
    (c : L.used j) (e : σ j = (M (R.ofAxis i)).time) :
    R.permits (pull R M i j) (M (R.ofAxis i)).pin := by
  have a : M (R.ofAxis (M (R.ofAxis i)).pin) = M (R.ofAxis i) := b.anchor _
  have d : (M (R.ofAxis i)).pin ≠ (M (R.ofAxis j)).pin := by
    intro v
    have g := b.early _ c
    rw [e,b.pin_eq v] at g
    exact g.false
  have l : pull R M i j (R.ofAxis (M (R.ofAxis i)).pin) = pull R M i j (R.ofAxis i) :=
    merge_congr a
  simp only [Hubs.permits,l,pull_at,ite_true]
  exact ⟨(b.permits _ c).1,d⟩

/-! Each step removes at least one outstanding axis from one of the three sets, adding none to the others. -/
namespace Good
variable (b : Good E A P u)

include b

theorem drop (d : Move R A P u v) : due R v < due R u := by
  have l (j) : (u.M (R.ofAxis j)).live → (v.M (R.ofAxis j)).live := b.live d _
  have p := b.permits d
  have m := d.used
  unfold due
  cases d with
  | @wake i t x _ _ c q =>
    have v : ((u.wakeAt R i t x).M (R.ofAxis i)).live := by
      simp only [Desk.wakeAt,wake_here];exact b.frame.pos q.issued
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_of_lt_of_le (missing_lt l c v) (missing_le p)) (missing_le m)
  | @rise i j _ _ _ _ h e =>
    have t := missing_lt p (b.frame.passive (R.ofAxis i)) (b.frame.release h e)
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_of_le_of_lt (missing_le l) t) (missing_le m)
  | issue _ _ c _ _ =>
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add (missing_le l) (missing_le p))
      (missing_lt m c (Or.inl rfl))

end Good

end Delayed

end NR53.Skew.Hubs
