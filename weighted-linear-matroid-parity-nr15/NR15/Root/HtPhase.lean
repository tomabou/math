import NR15.Root.HighSize
import NR15.Summit.Exit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type}
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}


def Fits (t : Stage F) (c g : ℕ) :=
  0 < g → c + logFactor t.rows + 1 ≤ maxClock t + Nat.log 2 g

theorem Fits.room (a : Fits t j g) (b : 0 < g) (l : g ≤ t.rows) : j < maxClock t := by
  have e : Nat.log 2 g ≤ logFactor t.rows :=
    Nat.log_mono_right (l.trans (Nat.le_add_right _ _))
  have := a b
  omega

theorem Fits.next (a : Fits t j g) (b : 0 < g) : Fits t (j+1) (2*g) := by
  intro _
  have := a b
  rw [Nat.mul_comm, Nat.log_mul_base (by decide) b.ne']
  omega

structure System (F S X : Type) [Field F] [DecidableEq F] where
  code : Stage F → S → X
  read : (t : Stage F) → S → t.Snapshot
  shown : (t : Stage F) → S → t.Snapshot
  tick : S → ℕ
  ok : Stage F → S → Prop
  limit : Stage F → ℕ
  ask : Stage F → S → ℕ → ℕ × S
  bill : Stage F → S → ℕ → ℝ
  show_eq : ∀ t s, ok t s → Summit.Trims t (read t s) (shown t s)
  move : ∀ t s g, ok t s → tick s < maxClock t → 0 < g → g ≤ t.rows →
    let y := ask t s g
    let a := read t s
    let b := read t y.2
    ok t y.2 ∧ tick y.2 = tick s + 1 ∧ b.dual = a.dual ∧
    Root.Capped t.array.matrix (markedCost t.charge a.chosen) a.dual a.chosen a.live
      b.chosen b.live g y.1
  one : ∀ t s g, ok t s → tick s < maxClock t → 0 < g → g ≤ t.rows → 1 ≤ bill t s g
  paid : ∀ {J : Type} (v : J → Stage F) (p : J → S) (g : J → ℕ),
    (∀ i, ok (v i) (p i)) → (∀ i, tick (p i) < maxClock (v i)) →
    (∀ i, 0 < g i) → (∀ i, g i ≤ (v i).rows) →
    Paced F (fun i => (code (v i) (p i),g i))
      (fun i => let y := ask (v i) (p i) (g i); (y.1,code (v i) y.2))
      (fun i => bill (v i) (p i) (g i)) (fun i => limit (v i))

namespace System
open NR15.Control.Machine (Loc Arg increment)
variable (a : System F S X)

def allowed (t : Stage F) (s : S) (g : ℕ) := a.ok t s ∧ Fits t (a.tick s) g
def valid (x : Loc F S) := a.allowed x.1 x.2.1 x.2.2 ∧ x.2.2 ≤ x.1.rows
def display (x : Loc F S) : Arg X := (x.1.rows,a.code x.1 x.2.1,x.2.2)
def advance (x : Loc F S) : Loc F S :=
  if x.2.2 = 0 then x else
    let y := a.ask x.1 x.2.1 x.2.2
    (x.1,y.2,increment x.1.rows x.2.2 y.1)
def expense (x : Loc F S) :=
  if x.2.2 = 0 then (1:ℝ) else a.bill x.1 x.2.1 x.2.2

theorem stay {x : Loc F S} (b : a.valid x) : a.valid (a.advance x) := by
  unfold advance
  split
  · exact b
  next v =>
    have h := Nat.pos_of_ne_zero v
    obtain ⟨w,e,_⟩ := a.move x.1 x.2.1 x.2.2 b.1.1 (b.1.2.room h b.2) h b.2
    refine ⟨⟨w,?_⟩,?_⟩
    · dsimp only [increment]
      split
      · exact fun z => (Nat.lt_irrefl _ z).elim
      rw [e]
      exact b.1.2.next h
    dsimp only [increment];split <;> omega

theorem one_expense {x : Loc F S} (b : a.valid x) : 1 ≤ a.expense x := by
  unfold expense; split
  · exact le_rfl
  next v =>
    have h := Nat.pos_of_ne_zero v
    exact a.one _ _ _ b.1.1 (b.1.2.room h b.2) h b.2

end System
end Guard
end NR15.Root.High
