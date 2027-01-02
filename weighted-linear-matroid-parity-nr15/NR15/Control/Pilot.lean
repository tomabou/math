import NR15.Control.Total

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

open Cost

/-- A high-price loop changes the numerical state while only its
encoding and the remaining live count are observable by the control. -/
structure Pilot (F S X : Type) [Field F] [DecidableEq F] where
  scale : Plan
  limit : ℕ
  encode : Stage F → S → X
  snap : (t : Stage F) → S → t.Snapshot
  first : Stage F → S
  next : Stage F → S → S
  go : Stage F → S → Bool
  due : Stage F → S → ℝ
  grant : Stage F → S → ℝ
  ok : Stage F → S → Prop
  start : ∀ t, ok t (first t)
  stay : ∀ t s, ok t s → ok t (next t s)
  done : ∀ t s, ok t s → go t s ≠ true → next t s = s ∧ due t s ≤ idle t
  pos : ∀ t s, ok t s → 0 ≤ grant t s
  one : ∀ t s, ok t s → 1 ≤ due t s
  open₀ : ∀ t, ∃ c l, High t.array.matrix t.charge t.first (snap t (first t)) c l ∧
    grant t (first t) ≤ scale.up t + scale.price t c l
  grow : ∀ t s, ok t s → go t s = true → ∀ c l,
    High t.array.matrix t.charge t.first (snap t s) c l →
    ∃ b z, High t.array.matrix t.charge t.first (snap t (next t s)) (c.append b) (l++z) ∧
      0 < b.area+b.special ∧
      due t s + grant t (next t s) ≤ grant t s + scale.price t b z
  openPaid : Paced F Stage.input (fun t => encode t (first t))
    scale.up (fun t => t.limit limit)
  advancePaid : ∀ {J : Type} (u : J → Stage F) (p : J → S),
    (∀ i, ok (u i) (p i)) →
    Paced F (fun i => encode (u i) (p i)) (fun i => encode (u i) (next (u i) (p i)))
      (fun i => due (u i) (p i)) (fun i => (u i).limit limit)

namespace Pilot
variable (a : Pilot F S X)
def run : Loop F (Stage F × S) X where
  encode x := a.encode x.1 x.2
  level x := x.1.limit a.limit
  ok x := a.ok x.1 x.2
  next x := (x.1,a.next x.1 x.2)
  fee x := a.due x.1 x.2
  one x := a.one x.1 x.2
  stay x := a.stay x.1 x.2
  bounded _ _ := le_rfl
  paid := a.advancePaid (fun i : {x : Stage F × S // a.ok x.1 x.2} => i.val.1)
    (fun i => i.val.2) (fun i => i.property)

def enter (t : Stage F) := (t,a.first t)
def point (t : Stage F) (n : ℕ) := (a.next t)^[n] (a.first t)
def work (t : Stage F) (n : ℕ) := a.run.charge (a.enter t) n
def stop (t : Stage F) := a.point t (fuel t)

theorem reach (t : Stage F) (n : ℕ) :
    a.run.reach (a.enter t) n = (t,a.point t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Loop.reach_next,ih,point,point,Function.iterate_succ_apply'];rfl

theorem at_point (t : Stage F) (n : ℕ) : a.ok t (a.point t n) := by
  have q := a.run.legal (s:=a.enter t) (a.start t) n
  rw [a.reach] at q
  exact q

theorem point_next (t : Stage F) (n : ℕ) :
    a.point t (n+1) = a.next t (a.point t n) := Function.iterate_succ_apply' ..

theorem work_next (t : Stage F) (n : ℕ) :
    a.work t (n+1) = a.work t n + a.due t (a.point t n) := by
  rw [work,Loop.charge_next,a.reach];rfl

end Pilot


end NR15.Control
