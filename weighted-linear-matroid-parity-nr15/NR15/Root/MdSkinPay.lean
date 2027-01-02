import NR15.Root.MdSkinny
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}
abbrev Step (F : Type) := ((ℕ × ℕ) × Replace.Packet F) × ℕ × Grid F
abbrev Work (F : Type) := Step F × ℕ

def prep (x : Work F) := size x.1.1.2 x.1.1.1.2 x.1.2.1 x.2
def sumAt (x : Work F) (j : ℕ) := add x.1.1.2 x.1.2.1 x.1.2.2 x.2 j
def saved (x : Work F) := row x.1.1.2 x.1.1.1.2 x.1.2.1 x.1.2.2 x.2

theorem paid_saved (a : ι → Work F) :
    Paid F a (fun i => saved (a i)) (fun i => (prep (a i) : ℝ) + 1) := by
  let T := fun i => (prep (a i):ℝ)+1
  have p : Budget T := fun _ => le_add_of_nonneg_left (by positivity)
  have q : Fixed F (prep (F:=F)) := by circuit
  have g : Fixed F (fun x : Work F × ℕ => sumAt x.1 x.2) := by circuit
  have y := q.payTab (.lit 0) g a p (fun _ => le_add_of_nonneg_right zero_le_one)
  have b : Fixed F (fun x : Work F × Mem F =>
      if (x.1.1.1.2.2.1.2 x.1.1.2.1).2.2.2.2 x.1.2 then x.2 else x.1.1.2.2 x.1.2) := by circuit
  exact (Paid.input.pair y).thenFixed b p

def finished (x : Step F) := turn x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2
def price (x : Step F) := cost x.1.1.1 x.1.1.2 x.1.2 x.2.1

theorem paid_finished (a : ι → Step F) :
    Paid F a (fun i => finished (a i)) (fun i => price (a i)) := by
  let T := fun i => price (a i)
  have b : Budget T := fun _ => positive ..
  let n := fun i => (a i).1.1.1
  let u := fun i => cellTime (a i).1.2 (a i).1.1.2 (a i).2.1
  have h : Fixed F (fun _ : Step F => fun _ : ℕ => (0:F)) := by circuit
  exact Replace.Partial.variable_tab (n:=n) (U:=u) (f:=fun i => row (a i).1.2
    (a i).1.1.2 (a i).2.1 (a i).2.2) b
    (fun _ _ _ => le_add_of_nonneg_left (by positivity)) 1
    (fun _ => by rw [Nat.cast_one,one_mul];exact le_add_of_nonneg_left zero_le_one)
    Paid.input.fst.fst.fst (h.paid a b) (paid_saved (fun j : Tick n => (a j.1,j.2.val)))

abbrev Input (F : Type) := ((ℕ × ℕ) × Replace.Packet F) × Grid F

def apply (x : Input F) := push x.1.1.1 x.1.1.2 x.1.2 x.2

theorem paid_apply (a : ι → Input F) (M : ι → ℕ)
    (b : ∀ i, ∀ j : Fin (a i).1.1.1, (Perch.stack (a i).1.2 j).card ≤ M i) :
    Paid F a (fun i => apply (a i))
      (fun i => budget (a i).1.1.1 (a i).1.1.2 (a i).1.2.1 (M i)) := by
  let T := fun i => budget (a i).1.1.1 (a i).1.1.2 (a i).1.2.1 (M i)
  have q : Budget T := fun i => le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (le_add_of_nonneg_right (by positivity))
  let l := fun i => (a i).1.2.1
  let u := fun i j => cost (a i).1.1.1 (a i).1.1.2 (a i).1.2 (l i-1-j)
  let s := fun i => build (a i).1.1.1 (a i).1.1.2 (a i).1.2 (a i).2
  refine Paid.amortized (n:=l) (s:=s) (U:=u) q (fun _ _ _ => positive ..) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact total (b i) _) Paid.input.fst.snd.fst
    Paid.input.snd ?_
  let p := fun j : Tick l => ((a j.1,j.2.val),s j.1 j.2.val)
  have f : Fixed F (fun x : (Input F × ℕ) × Grid F =>
      (x.1.1.1,x.1.1.1.2.1-1-x.1.2,x.2)) := by circuit
  exact (f.paid p (fun j => positive ..)).seq (paid_finished _)

end NR15.Root.Thin
