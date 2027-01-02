import NR15.Flag.RefitProbe
import NR53.InitLabPeriodWave
import NR15.Root.MdGuided
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
abbrev Map (F : Type) := Mem (ℕ × F × F)
variable {φ : Fin n → Fin n} {u : Map F}

def sample (mp : Map F) (X : Grid F) (i j : ℕ) :=
  termTwo (mp i).2 (mp j).2 (X i j) (X i (mp j).1)
    (X (mp i).1 j) (X (mp i).1 (mp j).1)

def grid (n : ℕ) (mp : Map F) (X : Grid F) (rows : Ids) :=
  rectangle rows.1 n (fun k j => sample mp X (rows.2 k) j)

def multiply (n : ℕ) (r : Mem Bool) (mp : Map F) (X : Grid F) :=
  let rows := enumerate r n
  Flip.writeRows rows.2 (grid n mp X rows) rows.1

structure Paired (r : Mem Bool) (φ : Fin n → Fin n) (u : Map F) : Prop where
  valid : ∀ i : Fin n, (u i.val).2.2 = 0 ∨ (u i.val).1 = (φ i).val
  colors : ∀ i, r (φ i).val = r i.val

theorem Paired.moves (w : Paired r φ u) (v : Match.Lined (fun i => r i.val) K V) :
    Match.Lined (fun i => r i.val) (Repair.transport (axisChange φ u) K) (multiply n r u V) := by
  rw [axisChange,← by_pair_at]
  intro i j h
  have f := enumerate_spec r n
  obtain ⟨k,t,s⟩ := f.all i.val i.isLt h
  rw [multiply,← s,Flip.writes _ f.inject k t]
  rw [grid,rectangle_in _ t j.isLt,s]
  have g : r (φ i).val = true := (w.colors i).trans h
  simp only [sample,pairsAt,Matrix.of_apply,termTwo]
  rcases w.valid i with a|a <;> rcases w.valid j with b|b <;>
    simp [a,b,v i _ h,v (φ i) _ g]

abbrev Input (F : Type) := (ℕ × Mem Bool) × Map F × Grid F

theorem paid_multiply (a : ι → Input F) :
    Paid F a (fun i => multiply (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2)
      (fun i => Reduce.Peel.area ((a i).1.1,(a i).1.2,(a i).2.2)) := by
  let B := fun i => Reduce.Peel.area ((a i).1.1,(a i).1.2,(a i).2.2)
  have h (i) := Reduce.Peel.area_ok ((a i).1.1,(a i).1.2,(a i).2.2)
  have s : Budget B := fun i => (h i).1
  let X := Input F
  have e := Fixed.enumerate
    (show Fixed F (fun x : X => x.1.1) by circuit)
    (show Fixed F (fun x : X × ℕ => x.1.1.2 x.2) by circuit)
    a s (fun i => (h i).2.2.1)
  let Y := X × Ids
  have z := (Paid.input.pair e).seq (Fixed.payRect
    (show Fixed F (fun x : Y => x.2.1) by circuit)
    (show Fixed F (fun x : Y => x.1.1.1) by circuit)
    (show Fixed F (fun x : (Y × ℕ) × ℕ =>
      sample x.1.1.1.2.1 x.1.1.1.2.2 (x.1.1.2.2 x.1.2) x.2) by circuit)
    _ s (fun i => (h i).2))
  exact (e.pair z).seq (Flip.paid_write _ s (fun i => (h i).2.1))

end NR15.Flag.Refit
