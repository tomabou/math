import LDMI.Play

/-! A full global search interval has a fixed linear iteration limit.
The potential and the flag are ghost variables. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {U : V → Menu V} {n : ℕ} {A B : Stop I z}
set_option linter.unusedSectionVars false

theorem descend_fixed {X : Type*} {p : ℕ → X → X} {x : X}
    (h : ∀ i, p i x = x) (n : ℕ) : descend p n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,h,ih]

def LeftIn (I : Problem V K W) (r : State V K W) (U : V → Menu V) (n : ℕ) :=
  6 * Fintype.card V + 2 < n ∨
  ∃ A : Stop I .all, r = A.next ∧ U = A.t.guide ∧
    ∃ b : Bool, (b → ∃ D, Plateau D A) ∧ A.rank b < n

theorem LeftIn.step {D : Stop I .all} (a : LeftIn I r U (n+1)) (m : Leads r U D) :
    LeftIn I D.next D.t.guide n := by
  right
  refine ⟨D,rfl,rfl,?_⟩
  rcases a with h|⟨A,rfl,rfl,b,g,k⟩
  · exact ⟨false,by simp,by have := D.rank_le false; omega⟩
  have p : Follows A D := m
  exact ⟨_,fun e => ⟨A,p,of_decide_eq_true e⟩,lt_of_lt_of_le (p.drop b g) (Nat.le_of_lt_succ k)⟩

variable [DecidableEq K]

def Sweep.globalStep (w : Sweep V) (base : V) (f : Frame V) (_ : ℕ)
    (x : Round V K W) : Round V K W :=
  x.elim (w.play base f .all) Sum.inr

def readRound (x : Round V K W) : Decision V K W := x.elim (fun _ => none) id

def Sweep.interval (w : Sweep V) (base : V) (f : Frame V) (x : Desk V K W) :=
  readRound (descend (w.globalStep base f) (6 * Fintype.card V + 3) (.inl x))

theorem Waiting.global_aux (a : Waiting I r .all U) (l : LeftIn I r U n)
    (w : Sweep V) (base : V) :
    DecisionOk I r.S (readRound (descend (w.globalStep base I.f) n (.inl (r,U)))) := by
  induction n generalizing r U with
  | zero =>
    rcases l with h|⟨_,_,_,_,_,h⟩ <;> omega
  | succ n ih =>
    rw [descend]
    change DecisionOk I r.S (readRound (descend _ n (w.play base I.f .all (r,U))))
    have m := a.play w base
    cases e : w.play base I.f .all (r,U) with
    | inr y =>
      rw [e] at m
      rw [descend_fixed (p := w.globalStep base I.f) (x := .inr y) (fun _ => rfl)]
      exact m.2
    | inl x =>
      rw [e] at m
      obtain ⟨D,p,rfl⟩ := m
      have g : Waiting I D.next .all D.t.guide := ⟨D.halt.move_correct D.w,
        D.halt.move_space D.δ,D.halt.move_equip D.δ,D.halt.running⟩
      rw [← p.roots]
      exact ih g (l.step p)

theorem Waiting.interval (a : Waiting I r .all U) (w : Sweep V) (base : V) :
    DecisionOk I r.S (w.interval base I.f (r,U)) :=
  a.global_aux (.inl (by omega)) w base

end LDMI
