import FastLDMI.Blocking.Pipe.DriveUnique

/-! Each full checkpoint spends its allowance at one layer. A partial checkpoint is charged to a caller, hence to at most one copy of each lower layer. This proves the dispatch bound without relaying dummy messages. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

def Economy (d : Engine I A S) (L cap depth : ℕ) :=
  ∀ ⦃s xs C t win a n⦄, d s xs C t win a n → n * cap ≤ depth * (a.gas L C + cap)

theorem Economy.push {d : Engine I O Y} {k : ℕ}
    (lower : Economy d L cap k) (p : Driver I A O S) :
    Economy (Push L cap p d) L cap (k+1) := by
  intro s xs C t win a n h
  induction h with
  | win q z | idle q z =>
    have g := lower z
    rw [Bill.gas_join]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at g ⊢
    omega
  | @again s u xs C t vs zs a v b m final w e n q z r ih =>
    have g := lower z
    have l := q.range.1 rfl
    have f := Nat.mul_le_mul_left k l
    rw [Bill.gas_join,Bill.gas_join]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at g ih ⊢
    omega

theorem Drive.economy (root : Tower I A S) (L cap : ℕ) :
    Economy (Drive L cap root) L cap root.depth := by
  induction root with
  | endpt =>
    intro s xs C t win a n h
    change EndDrive _ _ _ _ _ _ _ at h
    cases h <;> simp
  | layer p _ ih => exact ih.push p

end FastLDMI.Blocking.Route.Pipe.Spool
