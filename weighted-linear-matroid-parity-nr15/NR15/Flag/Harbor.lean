import NR15.Flag.SummitSigned
import NR15.Flag.MixedTrim

/-! The mixed readout uses a mask on physical names. Inactive
columns revert to original prices, ranks and matrix vectors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Summit
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}



abbrev Dock (F : Type) := Summit.Pack F × Mem Bool
def view (a : Dock F) : Atlas.Frame F := ((Summit.all a.1).1,a.2)
def matrix (a : Dock F) :=
  rectangle a.1.2.2.1 a.1.2.1 (fun i j => Atlas.pairs (view a) j i)
abbrev Notes := Mem ℕ × Mem ℤ × Mem Ids
abbrev File (F : Type) := Dock F × Vault.Receipt
def line (b : File F) (i : ℕ) := if b.1.2 i then b.2.1 i else 0
def due (b : File F) (i : ℕ) := if b.1.2 i then b.2.2.1 i else Vault.amount b.1.1.1.1 i
def notes (b : File F) : Notes :=
  (tab 0 b.1.1.2.1 (line b),tab 0 b.1.1.2.1 (due b),b.2.2.2)
def showAt (a : Dock F) : Mixed.Display F :=
  (matrix a,notes (a,book a.1))

def Fits (δ : ℝ) (a : Dock F) (t : ℝ) :=
  Vault.Fits (Summit.read a.1) t ∧ Atlas.ready δ (view a) ∧
  Atlas.fee δ (view a) ≤ t ∧ core a.1.2.1 a.1.2.2.1 ≤ t

variable {a : ι → Dock F} (pos : 0 < δ) (w : ∀ i, Fits δ (a i) (T i))

include w
theorem paid_book : Paid F a (fun i => book (a i).1) T :=
  ((show Fixed F (fun z : Dock F => Summit.read z.1) by circuit).paid a (fun i => (w i).1.1)).seq
    (Vault.paid_deliver (fun i => (w i).1))

theorem paid_notes : Paid F a (fun i => notes (a i,book (a i).1)) T := by
  have b : Budget T := fun i => (w i).1.1
  have h := fun i => (Atlas.area_bounds (w i).2.2.2).1
  have v := Paid.input.pair (Harbor.paid_book w)
  have x : Fixed F (fun z : File F => z.1.1.2.1) := by circuit
  have r : Fixed F (fun z : File F × ℕ => line z.1 z.2) := by circuit
  have p : Fixed F (fun z : File F × ℕ => due z.1 z.2) := by circuit
  exact (v.seq (x.payTab (Fixed.num 0) r _ b h)).pair
    ((v.seq (x.payTab (Fixed.int 0) p _ b h)).pair v.snd.snd.snd)

include pos
theorem paid_matrix : Paid F a (matrix ∘ a) T := by
  have b : Budget T := fun i => (w i).1.1
  have k : Fixed F (fun z : Dock F => view z) := by circuit
  have q := (k.paid a b).seq (Atlas.paid_pairs pos b
    (fun i => (w i).2.1) (fun i => (w i).2.2.1))
  let X := Dock F × Grid F
  have l : Fixed F (fun z : X => z.1.1.2.2.1) := by circuit
  have m : Fixed F (fun z : X => z.1.1.2.1) := by circuit
  have f : Fixed F (fun z : (X × ℕ) × ℕ => z.1.1.2 z.2 z.1.2) := by circuit
  refine (Paid.input.pair q).seq (l.payRect m f _ b ?_)
  intro i
  obtain ⟨u,v,_,h⟩ := Atlas.area_bounds (w i).2.2.2
  exact ⟨v,u,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _)).trans h⟩

theorem paid : Paid F a (showAt ∘ a) T :=
  (paid_matrix pos w).pair (paid_notes w)

end NR15.Flag.Ordered.Bottom.Pass.Harbor
