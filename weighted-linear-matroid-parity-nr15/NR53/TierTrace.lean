import NR53.TierCall
import NR53.WatchCharge
import NR53.TierPotential

/-! A call and a possible restart. The starting count is kept throughout the stage. Receipts refer to the returned choices, including a final crossing. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff

section
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]

def left (k : ℕ) (x : Request F) := (x.1.left (invoke k x)).card

def excess (k : ℕ) (x : Request F) :=
  if x.2.2.2 then 0 else if x.2.2.1 < x.2.1^5 then 0 else exceed (cut k x) (x.1.length (invoke k x))

def spent (k : ℕ) (x : List (Request F)) := (x.map (fee k)).sum
def crossed (k : ℕ) (x : List (Request F)) := (x.map (excess k)).sum

variable {a b t d : ℕ} {x : Request F} {y : List (Request F)}

end

/-! A complete common stage or a rule-three stage. The number of restarts and all their gains are charged to the numerical prefix. -/
section
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {K : Selection p}
open Ordinary Rack Loom
variable [DecidableEq F]
open Snapshot
variable {e : ℕ} {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p e}
  {b d : Counts} {x y : List (Request F)}

section

omit [DecidableEq F] in
theorem concat (h : Prefix A c X Y b) (j : Prefix A c Y Z d) :
    Prefix A c X Z (b.append d) := by
  induction j with
  | start => exact h
  | @more M N i j _ a ih =>
    rw [show b.append (i.append j) = (b.append i).append j by simp [Counts.append,Nat.add_assoc]]
    exact ih.more a

def coins (b : Counts) := b.added+b.removed
def credit (u : ℕ) (X : Snapshot r p e) := Interval.reserve u X.live.card X.todo
def fuel (X Y : Snapshot r p e) (b : Counts) := coins b + (X.live.card-Y.live.card)
def due (u : ℕ) (X Y : Snapshot r p e) (b : Counts) :=
  (b.area + fuel X Y b)*u^8 + b.special*whole u

structure Statement (k u : ℕ) (X Y : Snapshot r p e) (b : Counts) (x : List (Request F)) : Prop where
  bound : spent k x + credit u Y ≤ credit u X + due u X Y b
  lengths : crossed k x ≤ 32*fuel X Y b

theorem special (k u : ℕ) (v : Prefix A c X Y b) (prog : Y.todo ≤ X.todo)
    (l : 0 < b.special) (z : Loom F) (t : ℕ) :
    Statement k u X Y b [(z,u,t,true)] := by
  have g := gain_mono u (card_le_card v.account.sub)
  have m := stage_mono u prog
  have w : whole u ≤ b.special * whole u := Nat.le_mul_of_pos_left _ l
  constructor
  · simp only [spent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      fee,amount,ite_true,credit,Interval.reserve,due]
    omega
  · simp [crossed,excess]

end

end

end NR53.Interval
