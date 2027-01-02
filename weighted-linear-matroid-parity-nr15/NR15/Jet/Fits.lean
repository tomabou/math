import NR15.Jet.Receive
import NR15.Jet.Gate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

structure Fits (a : Return δ k x) (T : ℝ) (E : ℕ) : Prop where
  space : (fund x:ℝ) ≤ T
  pre : ticket δ x ≤ T
  start : fee δ x ≤ T
  down : bill a.q ≤ T
  reading : readPrice x ≤ T
  whole : fare δ a.q ≤ T
  marks : a.q.group.measure ≤ T
  climb : a.T ≤ T
  last : settling a ≤ T
  time : logFactor (fund x) ≤ E
  delay : a.q.group.delay ≤ E

theorem FitTime (a : Return δ k x) (p : 0 < δ) :
    Shell.price (profile a) ≤ ticket δ x ∧ Shell.wait (profile a) ≤ logFactor (fund x) := by
  have e := Bay.room x
  have r := e.rank
  have b := e.wide
  have m : Press.Room δ (block x) (G₁ x) (fund x) := by
    have h : 0 < block x*block x := by omega
    exact ⟨Nat.pos_of_mul_pos_left h,Nat.le_add_right ..,by omega,p⟩
  have w := a.posted
  have s : (profile a).1.1.width ≤ wide₁ x := w.size
  have v : (profile a).1.1.rows ≤ rank₁ x := w.rows
  have c : (profile a).1.1.count ≤ 10*wide₁ x := w.count
  have u : (profile a).2.1.1 ≤ 6*rank₁ x := w.pages
  constructor
  · apply m.writing (i:=(profile a).1.1.width) (c:=(profile a).1.1.count)
      (d:=(profile a).1.1.rows) (b:=(profile a).2.1.1) <;> omega
  apply logFactor_mono
  have t := e.floor
  exact u.trans (by omega)

variable (r : ∀ i, Fits (A i) (T i) (E i))
include r
theorem budget : Budget T := by
  intro i
  exact le_trans (Nat.one_le_cast.mpr (show 1 ≤ fund (X i) by have := space (X i);omega)) (r i).space


end NR15.Jet
