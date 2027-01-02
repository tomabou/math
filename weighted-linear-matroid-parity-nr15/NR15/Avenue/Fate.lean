import NR15.Avenue.Row

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


def slot (f : ℕ → ℕ) (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n) (d : ℕ) :=
  f (dest a b L i d)

def Fresh (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n) (g : Fin n → ℕ) (d : ℕ) :=
  width a b L i ≤ d ∧ d < g i

structure Fate (κ : Archive F (Fin n)) (a b : Deck F n) (L : List (Stroke F n))
    (χ : Fin n → Bool) (π ρ : Fin n → ℤ) (i : Fin n) (g : Fin n → ℕ) (f : ℕ → ℕ) :
    Prop where
  course : Course χ a b L π ρ
  closed : Closed a g
  sums : Sums b
  row : Route κ b ρ i 0 κ.count f

namespace Fate
variable (q : Fate κ a b L χ π ρ i g f)
include q

theorem carry (z : Fresh a b L i g d) :
    dest a b L i d < high b i ∧ point a i d = point b i (dest a b L i d) := by
  have e := q.course.trail
  obtain ⟨l,r,_⟩ := e.survivor q.course.stable z.1 (z.2.trans_le (q.closed.short _))
    (target e z.1)
  exact ⟨l,r⟩

theorem pin (z : Fresh a b L i g d) :
    base a π d (tip a d i) = Height.beginAt κ (slot f a b L i d) := by
  have e := q.course.trail
  have m := z.2.trans_le (q.closed.short _)
  have l := e.left.member m.le
  obtain ⟨u,v⟩ := common e z.1 m (target e z.1) l
  have y := (q.closed.full i _ z.2 _ l).trans_le (q.closed.short _)
  have h := (q.course.retain u y v).2.2
  obtain ⟨o,k⟩ := q.carry z
  rw [slot,(q.row.stamp _ o).2.2.base,h]
  exact congrArg (base b ρ _) (congrArg Prod.fst k)

theorem same (z : Fresh a b L i g d) (x : Fin n) :
    κ.zone (slot f a b L i d) x ↔ x ∈ zone a d i := by
  obtain ⟨o,k⟩ := q.carry z
  rw [slot,support q.row q.course.trail.right o,show zone a d i = _ from
    congrArg Prod.snd k];rfl

theorem area (z : Fresh a b L i g d) :
    slot f a b L i d < κ.count ∧ 0 ≤ Height.lengthAt κ (slot f a b L i d) := by
  have t := (q.row.stamp _ (q.carry z).1).2
  exact ⟨t.1,by rw [slot,t.2.time];positivity⟩

theorem eqn (z : Fresh a b L i g d) :
    Mouth.key a π i d =
      Height.beginAt κ (slot f a b L i d) + depot b (dest a b L i d) i :=
  congrArg₂ (· + ·) (q.pin z) (q.course.retain z.1 (z.2.trans_le (q.closed.short _))
    (target q.course.trail z.1)).2.1

end Fate


end NR15.Avenue
