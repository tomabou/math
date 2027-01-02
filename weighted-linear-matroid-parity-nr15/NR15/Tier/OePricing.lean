import NR15.Tier.ObRoll
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}


abbrev Band (F : Type) := (Moves F × ℕ) × Log.Book F × ℕ

def row (x : Band F) (h i : ℕ) (b : Log.Book F) :=
  push (x.1.1.2.1 (x.1.2+h)) i (x.1.1.2.2 (x.1.2+h) i) b

theorem wire : Fixed F (fun x : (((Band F × ℕ) × Log.Book F) × ℕ) × Log.Book F =>
    row x.1.1.1.1 x.1.1.1.2 x.1.2 x.2) := by wireStep

theorem pay_band (a : ι → Band F) (t : Budget T)
    (b : ∀ i, ((a i).2.2:ℝ) * ((a i).1.1.1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i => record (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let N := fun i => ((a i).1.1.1.1:ℝ)+1
  let l := fun i => (a i).2.2
  let s := fun i => record (a i).1.1 (a i).1.2 (a i).2.1
  have g : Budget N := by intro i;dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) (a i).1.1.1.1]
  apply Paid.loop (s:=s) (n:=l) t g 1 (by simpa [N,l] using b)
  · exact Paid.input.snd.snd
  · exact Paid.input.snd.fst
  have h : Budget (fun j : Tick l => N j.1) := fun j => g j.1
  let x := fun j : Tick l => ((a j.1,j.2.val),s j.1 j.2.val)
  exact (show Fixed F (fun x : (Band F × ℕ) × Log.Book F => x.1.1.1.1.1.1) by wireStep).payScan
    Fixed.right wire x h (by intro i;dsimp [x,N];linarith)

theorem pay_record {X : Type} {a : ι → X} {d m : ι → ℕ} {g : ι → Moves F}
    {z : ι → Log.Book F} (p : Paid F a g T) (q : Paid F a d T)
    (v : Paid F a z T) (x : Paid F a m T) (t : Budget T)
    (b : ∀ i, (m i:ℝ)*((g i).1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i => record (g i) (d i) (z i) (m i)) T :=
  ((p.pair q).pair (v.pair x)).seq (pay_band _ t b)

end NR15.Reel
