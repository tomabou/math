import FastLDMI.TS2.Transfer.Display
import FastLDMI.TS2.Transfer.Product
import FastLDMI.TS2.Transfer.Survey

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Recursive Launch Border
variable {K : Type} [Field K] {m n : ℕ}
    {α g : Recursive.Labels m → K} {D : Finset (Fin m)} {A : PairTable m K}
    {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}
    {X : Info (Space m) K} {Q : Fin n → Finset (Space m)}
    {Z : Fin n → Finset (Recursive.Labels m)}
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {l : ℕ} {β : MM.Bank}
variable {a : Axis (Space m)} {ρ : Space m ≃ Fin (8*m+4)}

/-- The labels are addressed by a tag and their existing position. The
two axes and both permutations are fixed independently of the fields,
integer weights, entries and chosen supports. -/
def rig (β : MM.Bank) (a : Axis (Space m)) (ρ : Space m ≃ Fin (8*m+4)) (l : ℕ) :
    Strip.Rig (Fin (16*m+8)) (Space m ⊕ Space m) where
  n := 16*m+8
  k := 16*m+8
  u := .sum a a
  d := Strip.fin _
  α := ((ρ.sumCongr ρ).trans finSumFinEquiv).trans (finCongr (by omega))
  δ := Equiv.refl _
  T := 16*m+8
  l := l
  β := β

theorem rig_ok (v : β.Good) (a : Axis (Space m)) (ρ : Space m ≃ Fin (8*m+4))
    (b : 16*m+8 ≤ 2^l) : (rig β a ρ l).Good :=
  ⟨show 0 < 16*m+8 by omega,Nat.le_mul_of_pos_right _ (show 0 < 16*m+8 by omega),b,v⟩

def endgame [DecidableEq K] (β : MM.Bank) (a : Axis (Space m)) (ρ : Space m ≃ Fin (8*m+4)) (l : ℕ)
    (y : Store (Space m) K) (G : Matrix (Space m) (Space m) K)
    (W : Space m → Finset (Space m)) : Pulse (Fin (16*m+8) → Finset (Recursive.Labels m)) := do
  let p := rig β a ρ l
  let B ← contact β a ρ y.toBed G
  let R ← survey p y.m B (Launch.main m)
  display a y.m W R

def toll (β : MM.Bank) (K : Type) [Field K] (l m : ℕ) :=
  (1000000 + 1000*Flat.factor l)*(m+1)^2 + 2*TimeSplit.time β K (8*m+4) (8*m+4) (8*m+4)


end
end FastLDMI.TS2.Transfer
