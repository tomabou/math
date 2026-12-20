import LDMI.Rebuild

/-! Solver for the mandatory-index pair problem. At most |V|
passes are needed. All loops have computable bounds that depend
only on index counts. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {U : V → Menu V} {n : ℕ} {c : V → V} {x : Desk V K W} {y : Option (Desk V K W)}
set_option linter.unusedSectionVars false

def ValidAt (I : Problem V K W) (n : ℕ) : Option (Desk V K W) → Prop
  | some x => Stored I x ∧ x.1.S.card ≤ n
  | none => I.Spec none

def readAnswer (y : Option (Desk V K W)) := y.map fun x => x.1.F

theorem ValidAt.finish (h : ValidAt I 0 y) : I.Spec (readAnswer y) := by
  cases y with
  | none => exact h
  | some x => exact h.1.ordinary.finish (card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2))

theorem Stored.wait (a : Stored I (r,U)) (big : Roomy I.f) (ne : r.S.Nonempty) :
    Waiting I r .all U :=
  ⟨a.ordinary.all,big.all r,a.menu,ne⟩

variable [DecidableEq K]

def Sweep.restart (w : Sweep V) (base : V) (f : Frame V) (c : V → V)
    (d : Decision V K W) : Option (Desk V K W) :=
  d.map fun p => w.rebuild base f (p.1.augment w base f c p.2)

def Sweep.outerStep (w : Sweep V) (base : V) (f : Frame V) (c : V → V)
    (_ : ℕ) (y : Option (Desk V K W)) : Option (Desk V K W) :=
  y.bind fun x =>
    if x.1.S.Nonempty then w.restart base f c (w.interval base f x) else some x

def Sweep.solve (w : Sweep V) (base : V) (I : Problem V K W) (c : V → V) :=
  readAnswer (descend (w.outerStep base I.f c) (Fintype.card V) (some (I.init,Menu.point)))

theorem DecisionOk.restart {d : Decision V K W} {S : Finset V} (a : DecisionOk I S d)
    (b : S.card ≤ n + 1) (big : Roomy I.f) (m : Mirror I.f c) (w : Sweep V) (base : V) :
    ValidAt I n (w.restart base I.f c d) := by
  cases d with
  | none => exact a
  | some p =>
    obtain ⟨e,g,s⟩ := a
    have u := g.augment s m w base
    obtain ⟨q,h⟩ := u.rebuild big w base
    refine ⟨h,?_⟩
    rw [q]
    have roots := u.roots
    rw [e] at roots
    omega

theorem ValidAt.step (a : ValidAt I (n+1) y) (big : Roomy I.f) (m : Mirror I.f c)
    (w : Sweep V) (base : V) : ValidAt I n (w.outerStep base I.f c n y) := by
  cases y with
  | none => exact a
  | some x =>
    obtain ⟨r,U⟩ := x
    obtain ⟨g,h⟩ := a
    simp only [Sweep.outerStep,Option.bind_some]
    split
    next e => exact ((g.wait big e).interval w base).restart h big m w base
    next e => exact ⟨g,by simp [not_nonempty_iff_eq_empty.mp e]⟩

theorem Sweep.solve_spec (w : Sweep V) (base : V) (a : I.Good) (big : Roomy I.f)
    (m : Mirror I.f c) : I.Spec (w.solve base I c) := by
  refine ValidAt.finish (descend_ok (R := ValidAt I) (fun n _ y h => h.step big m w base) ?_)
  exact ⟨⟨a.start,fun _ hk => False.elim (notMem_empty _ hk)⟩,card_le_univ _⟩

end LDMI
