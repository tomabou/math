import FastLDMI.Global.Access
import FastLDMI.Global.Grid.Main
import FastLDMI.Pulse.Scalar

/-! # Initialization of the memory and digit-prefix arrays -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

open Numeric.Entry

variable [DecidableEq W] [DecidableEq K]
  {S : Initial T W I K} {l : ℤ} {c : I → ℤ} {F : Finset I → Prop} {g : ℤ}

/-- On a valid call c(i)=4(b(i)−l). Both halvings are exact. -/
def decodeEntry (l u : ℤ) := do
  let z ← scalar .halve u
  let t ← scalar .halve z
  intAdd t l

theorem decodeEntry_ok (l b : ℤ) :
    (decodeEntry l (Scaling.price b l)).val = b := by
  change 4*(b-l)/2/2+l = b
  omega

def decodeDigits (b : Axis I) (l : ℤ) (c : I → ℤ) :=
  tab b fun i => do
    let z ← Pulse.read c i
    decodeEntry l z

theorem decodeDigits_val (b : Axis I) (l : ℤ) (α : I → ℤ) :
    (decodeDigits b l (Scaling.marked α (fun _ => l))).val = α :=
  funext fun _ => decodeEntry_ok .. 

theorem decodeDigits_le (b : Axis I) (l : ℤ) (c : I → ℤ) :
    (decodeDigits b l c).time ≤ 4+b.len*19 :=
  tab_le (n:=15) b (fun _ => le_rfl)

def terminalPrice (a : Axis T) (S : Initial T W I K) :=
  tab a fun i => do
    let j ← ref (Sum.inl i : Axes T I)
    let u ← Pulse.read S.prices j
    intNeg u

theorem terminalPrice_le (a : Axis T) (S : Initial T W I K) :
    (terminalPrice a S).time ≤ 4+a.len*12 :=
  tab_le (n:=8) a (fun _ => le_rfl)

def fillMemory (a : Axis T) (b : Axis I) (S : Initial T W I K)
    (l : ℤ) (U : Store (Axes T I) K) := do
  let active ← mask a (fun _ => ref true)
  let p ← terminalPrice a S
  let m ← tab b (fun _ => ref (Mark.restart l))
  let o ← mask b (fun _ => ref false)
  let v ← mask b (fun _ => ref true)
  let h ← ref (Tier.Record.mk o v 0)
  let f ← ref (Tier.Install.Snapshot.mk h .empty U)
  ref (Memory.mk active p m f)

theorem fillMemory_val (a : Axis T) (b : Axis I) (S : Initial T W I K)
    (l : ℤ) (U : Store (Axes T I) K) (c : I → ℤ) :
    (fillMemory a b S l U).val = display (S.face l c) (Panel.ordinary (S.face l c) U) := by
  have f (A : Type) [Fintype A] [DecidableEq A] (s : Axis A) :
      (mask s fun _ => ref true).val = univ := by ext; simp [mask_val,Axis.mem_bits]
  have e : (mask b fun _ => ref false).val = ∅ := by ext; simp [mask_val,Axis.mem_bits]
  simp only [fillMemory,bind_val,ref_val,e,f]
  rfl

theorem fillMemory_le (a : Axis T) (b : Axis I) (S : Initial T W I K)
    (l : ℤ) (U : Store (Axes T I) K) :
    (fillMemory a b S l U).time ≤ 30+a.len*17+b.len*15 := by
  have e := mask_le a (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have j := mask_le b (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have h := mask_le b (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have m := tab_le b (p:=fun _ => ref (Mark.restart l)) (n:=1) (fun _ => le_rfl)
  have v := terminalPrice_le a S
  simp only [fillMemory,bind_time,ref_time]
  omega

end
end FastLDMI.Global
