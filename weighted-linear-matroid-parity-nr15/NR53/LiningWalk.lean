import NR53.LiningUnfold
import NR53.LiningMove

/-! At a real opening the top checks give the required priorities, and checks below it remain available for all its children. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w

variable (s : w.Primed base pivot (t+1)) (a : w.opening (w.parts.ofAxis i))
include s a

theorem open_mark :
    Marked base pivot t (evalAt n (hopBack x).1.1.1.2) (piles n (hopBack x))
      (w.splitOf i) (w.peel.pin i) := by
  have c := w.unseal_head a
  have b := (s i (by rw [w.shortening i a]; decide) a.2.1).2 _ c
  rw [w.unseal_part a] at b c
  have p : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [p]
  exact b.move c
    (fun j e => (w.unseal_data a (w.within_group e)).2.2.symm)
    (fun j e => w.unseal_price a (w.within_group e))

theorem open_priority (m : w.major i) :
    (pivot = false → ∀ l ∈ w.groupOf i, base i.val ≤ base l.val → w.peel.pin l = w.peel.pin i) ∧
    (pivot = true → w.guide.velocity i = 1 →
      w.price (w.guide.stage.pin i) = w.price i → w.peel.coeff i ≠ 0 →
      w.peel.pin i = w.peel.pin (w.guide.stage.pin i) ∧
      (w.peel.pin i = w.guide.stage.pin i ∨ base i.val < base (w.guide.stage.pin i).val)) := by
  have b := (s i (by rw [w.shortening i a]; decide) a.2.1).1 _ (w.unseal_head a)
  rw [w.unseal_part a] at b
  have y : i ∈ w.groupOf i := rfl
  have g := b (w.major_count m) i rfl
  rw [w.unseal_price a (w.group_pin i),w.unseal_price a y,(w.unseal_data a y).2.1] at g
  refine ⟨g.1,?_⟩
  intro e l u d
  have z : w.guide.stage.pin i ≠ i := by
    intro q
    rw [w.guide.speed,w.shortening i a,q] at l
    simp at l
  obtain ⟨f,r⟩ := g.2 e z u d
  exact ⟨Eq.symm f,r⟩

end

/-! The price change cancels the decrease in length. A dormant or shortening group that stays closed retains its static certificate. -/
section

include w

theorem held_mark (s : w.Primed base pivot (t+1)) (l : w.guide.stage.level i ≠ 2)
    (m : ¬ w.opening (w.parts.ofAxis i)) :
    Marked base pivot t (evalAt n (hopBack x).1.1.1.2) (piles n (hopBack x))
      (w.splitOf i) (w.peel.pin i) := by
  obtain ⟨a,b⟩ := w.hold_part m
  have p : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [a,b,p]
  have u := w.group_pin i
  have f := w.hold_stack m u
  rw [w.cold_store (by rwa [w.guide.stage.common]),w.guide.stage.common] at f
  refine (s i l).reduce.slide u ?_ ?_ ?_
  · intro j e
    rw [w.hold_stack m e,w.cold_tail (by rwa [w.group_level e])]
  · rw [f];split <;> simp [Pile.resize]
    omega
  intro y j e
  by_cases z : w.guide.stage.level i = 1
  · rw [ite_eq_left z] at f
    rw [f] at y
    simp only [Pile.resize] at y
    have h : elapsed x ≤ (piles n x (w.guide.stage.pin i)).1 := by omega
    rw [rewind,rewind,f]
    simp only [Pile.resize,Nat.cast_sub h,stretch,w.cold_charge z e]
    split <;> omega
  have b₁ := w.guide.stage.max i
  have b₂ : w.guide.stage.level i = 0 := by omega
  rw [ite_eq_right z] at f
  simp only [rewind,f,stretch,price,Guide.advance,w.guide.speed,w.group_level e,b₂]
  simp

end

/-! Only a static order on the forest at entry must be supplied. No priority assumptions on later guide choices are needed. -/
section

include w

include v in
theorem primed_next (s : w.Primed base pivot (t+1)) : v.Primed base pivot t := by
  intro i l
  obtain ⟨e,b⟩ := w.next_group v l
  rw [e,b]
  by_cases a : w.opening (w.parts.ofAxis i)
  · exact w.open_mark s a
  exact w.held_mark s (mt (w.grows v i) l) a

omit w in
structure Numbering (n : ℕ) (base : Mem ℕ) : Prop where
  inj : Function.Injective (fun i : Fin n => base i.val)
  bound : ∀ i : Fin n, base i.val < n

theorem primed_steps (b : Numbering n base)
    (s : ∀ u, w.Primed base u t) : w.AlignedSteps base t := by
  induction t generalizing U H D R x P with
  | zero => rw [AlignedSteps];trivial
  | succ t ih =>
    rw [AlignedSteps]
    refine ⟨⟨b.inj,b.bound,?_,?_⟩,fun v => ih v (fun u => w.primed_next v (s u))⟩
    · intro i j a e m l
      exact ((w.open_priority (s false) a m).1 rfl j e.symm l).symm
    · intro i a m
      exact (w.open_priority (s true) a m).2 rfl

theorem begin_steps (b : Numbering n base) (d : Begin n x base false t)
    (e : Begin n x base true t) : w.AlignedSteps base t := by
  apply w.primed_steps b
  intro u
  cases u
  · exact w.begin_primed d
  · exact w.begin_primed e

end

end NR53.Front.Look
