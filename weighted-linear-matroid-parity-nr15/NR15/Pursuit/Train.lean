import NR15.Pursuit.Relation

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

inductive Train (x : Source F n) (S : Set (Fin n)) (book : Mem Bank.Page) :
    ℕ → Bank.Old F n → Bank.Old F n → Fin n → Set (Fin n) → ℕ → ℕ → Prop
  | one {a a₀ : Bank.Old F n} {i : Fin n} {d : ℕ}
      (h : Handoff.Inside S a.owner) (l : Lead x a S i)
      (w : Meter.Step x a a₀ (book d) i) (e : Done x a₀ S) :
      Train x S book d a a₀ i (cell a i) 1 (a.pile (a.owner i)).1
  | more {a a₁ a₀ : Bank.Old F n} {i j : Fin n} {E : Set (Fin n)} {d k t : ℕ}
      (h : Handoff.Inside S a.owner) (l : Lead x a S i)
      (w : Meter.Step x a a₁ (book d) i) (v : Train x S book (d+1) a₁ a₀ j E k t) :
      Train x S book d a a₀ i E (k+1) (t+(a.pile (a.owner i)).1)

namespace Train
variable (v : Train x S book d a a₀ i E k t)
include v

theorem first : Lead x a S i := by cases v <;> assumption
theorem live : x.State a := by
  cases v with
  | one _ _ w | more _ _ w => exact w.state

theorem last : x.State a₀ ∧ Done x a₀ S ∧ Handoff.Inside S a₀.owner := by
  induction v with
  | one h _ w e => exact ⟨w.post,e,passage h w⟩
  | more _ _ _ _ ih => exact ih

theorem path :
    Chain.Path x.color book d k (a.slots i) a a₀ (cell a i) E t := by
  induction v with
  | one _ _ w => exact .single w.slot
  | @more a z b i j _ _ _ _ h l w p ih =>
    have m := close h l w p.first
    have f : j ∈ cell a i := m (show j ∈ cell z j from rfl)
    rw [w.slots,ite_eq_left f] at ih
    exact .cons w.slot ih m

theorem depth (h : j ∈ E) :
    x.load a j = x.load a₀ j + t ∧ a.slots j = a.slots i := by
  induction v with
  | one _ _ w => exact ⟨w.time h,w.uniform h⟩
  | more s l w p ih =>
    have m := close s l w p.first (p.path.support h)
    exact ⟨by rw [w.time m,(ih h).1,Nat.add_assoc],w.uniform m⟩

theorem touches : ∃ j ∈ E, j ∈ x.hit := by
  induction v with
  | one _ l _ => exact ⟨_,rfl,l.hit⟩
  | more _ _ _ _ ih => exact ih

theorem fit : a.slots i + t ≤ x.cap := by
  obtain ⟨j,e,_⟩ := v.touches
  obtain ⟨h,g⟩ := v.depth e
  have := v.live.room j
  omega

theorem positive : 0 < k ∧ k ≤ t := ⟨v.path.pos,v.path.time⟩

end Train

end NR15.Pursuit
