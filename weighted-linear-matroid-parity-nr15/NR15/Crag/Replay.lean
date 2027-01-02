import NR15.Root.HiCash
import NR15.Lith.Unseen
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crag

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge

open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

variable {R : Refill.File F} {L : Set (Fin n)} {D : Plate F n}
  {u v : Fin n → Fin n → F} {φ : Ext F (Fin n → F) →ₗ[F] F}
open NR15.Lith

def Starts (c : Refill.Cell F) (j : ℕ) :=
  if c.2.2.2.1 = 0 then c.1 = j ∧ c.2.2.1 = 0 else
    (c.2.2.2.2 0).2.1 = j ∧ (c.2.2.2.2 0).1 = 0

theorem starts (R : Refill.File F) (i k : ℕ) : Starts (R.cell i k) (R.root i) := by
  induction k with
  | zero => exact And.intro rfl rfl
  | succ k ih =>
    change Starts (R.write i k (R.cell i k)) _
    simp only [File.write]
    split
    · simp only [Starts,Pile.add,Nat.succ_ne_zero,ite_false,store]
      by_cases e : (R.cell i k).2.2.2.1 = 0
      · simp only [e,↓reduceIte]
        simpa only [Starts,e,↓reduceIte] using ih
      simpa only [Starts,e,Ne.symm e,↓reduceIte] using ih
    exact ih

theorem recorded (R : Refill.File F) (i : Fin n) (k : ℕ) :
    (R.pile n k i).2.1 = count R.tape i k :=
  (Logbook.length _ (R.cell i.val k).1).symm.trans
    (congrArg List.length (from_file R i.val k))

theorem memory (c : Catalog n x R.tape) (d : k ≤ R.count) (m : t < count R.tape i k) :
    fragment x i t = shaft (R.pile n k i) (R.cell i.val k).1 t := by
  obtain ⟨l,h,q,v⟩ := selected m
  have e := c.value (h.trans_le d) q
  have a := at_level q h
  rw [← from_file R] at a
  have g := up q h
  rw [← recorded R i k] at g
  change (path (R.pile n k i) _)[_]? = _ at a
  rw [peek g,v] at a
  exact (congrArg (fragment x i) v.symm).trans (e.symm.trans (Option.some.inj a.symm))

end NR15.Crag
