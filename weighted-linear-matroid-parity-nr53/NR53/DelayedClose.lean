import NR53.DelayedGood
import NR53.DelayedChain
import NR53.DelayedDrop

/-! A terminal state satisfies both exit conditions. If a protected axis has a pending contact, its group can be activated using an allowed alternative. -/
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

namespace Good
variable (b : Good E A P u)

include b

theorem candidate (h : i ∈ A) (p : R.permits u.M i) (c : ¬u.L.used i) :
    ∃ v, Move R A P u v := by
  by_cases t : Pressure D R u.M u.L u.order i
  · obtain ⟨j,a,e,_⟩ := b.frame.can_rise p t
    exact ⟨_,.rise h p c t a e⟩
  obtain ⟨a,e⟩ := keep_exists R u.M (u.L.add i (R.ray u.M i)) i
  exact ⟨_,.issue h p c t e⟩

theorem choose_pin (h : i ∈ A) (c : ¬(u.M (R.ofAxis i)).live)
    (a : Heard D u.L u.order i) :
    ∃ j ∈ A, ¬P j ∧ R.ofAxis j = R.ofAxis i ∧
      ∃ t x, First D u.L u.order j t x := by
  by_cases l : P i
  · obtain ⟨j,r,m,e,w⟩ := b.valid _ h l c
    exact ⟨j,r,m,e,first_of w⟩
  exact ⟨i,h,l,rfl,first_of a⟩

theorem progress (t : ¬u.Done R A) : ∃ v, Move R A P u v := by
  by_contra m
  apply t
  refine ⟨fun _ h p => by_contra fun c => m (b.candidate h p c),?_⟩
  intro i h d a
  obtain ⟨j,l,r,e,t,x,q⟩ := b.choose_pin h d a
  exact m ⟨_,.wake l r (by rwa [e]) q⟩

end Good

/-! Termination at every permission cut, with a single transition bound covering all successive cuts. -/
theorem Chain.bound (d : Chain R A P u v r) (b : Good E A P u) :
    r + due R v ≤ due R u := by
  induction d with
  | nil => simp
  | step a t h =>
    have p := (a.good b).drop t
    omega

theorem Good.close {u : Desk F H I} (b : Good E A P u) :
    ∃ v r, Chain R A P u v r ∧ Good E A P v ∧ v.Done R A := by
  by_cases h : u.Done R A
  · exact ⟨u,0,.nil,b,h⟩
  obtain ⟨v,d⟩ := b.progress h
  obtain ⟨w,r,a,g,t⟩ := (b.follow d).close
  exact ⟨w,1+r,(Chain.step .nil d).trans a,g,t⟩
termination_by due R u
decreasing_by exact b.drop d

theorem Chain.total (d : Chain R A P u v r) (b : Good E A P u) :
    r ≤ 3 * Fintype.card I :=
  (Nat.le_add_right _ _).trans ((d.bound b).trans (due_le _ _))

theorem Good.init (E : R.Resolution) (h : HubsIn R A)
    (a : Valid D R R.blank Posted.nil (fun _ => 0) A P) :
    Good E A P (Desk.init R) :=
  ⟨start E,zone_start ..,⟨Nat.lt_succ_self 1,fun _ y => False.elim y⟩,a,h⟩

theorem Good.enlarge (b : Good E A P u) (e : A ⊆ B) (h : HubsIn R B)
    (a : Valid D R u.M u.L u.order B P) :
    Good E B P u :=
  ⟨b.frame,b.zone.enlarge e,b.fresh,a,h⟩

end Delayed

end NR53.Skew.Hubs
