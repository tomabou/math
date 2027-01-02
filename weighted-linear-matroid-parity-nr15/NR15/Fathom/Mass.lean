import NR15.Survey.Paid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook
local notation "P₀" => Old.area n κ


def stake (p : Mouth.Scale) (κ : Replace.Packet F) (o i : ℕ) :=
  if (κ.2.1.2 o).2.2.2.2 i then Mouth.value p i else 0

def volume (p : Mouth.Scale) (κ : Replace.Packet F) (o : ℕ) :=
  scan 0 (fun i a => a + stake p κ o i)

theorem volume_eq (p : Mouth.Scale) (κ : Replace.Packet F) (o n : ℕ) :
    volume p κ o n = ∑ i ∈ range n, stake p κ o i := by
  induction n with
  | zero => simp [volume,scan]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl

theorem true_mass (p : Mouth.Scale) (κ : Replace.Packet F) (o n : ℕ) :
    volume p κ o n = Mouth.mass p (Old.area n κ o) := by
  rw [volume_eq,← Fin.sum_univ_eq_sum_range,Mouth.mass]
  simp only [stake,←sum_filter]
  congr 1
  ext i
  rw [mem_filter,Set.mem_toFinset,and_iff_right (mem_univ i)]
  rfl

def query (n : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table) (k o : ℕ) :=
  decide (cut D (k+1) ≤ o) ||
    (decide (cut D k ≤ o) && decide (p.2.2 < volume p κ o n))

def border (n : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table) (k : ℕ) :=
  Bisect.boundary (query n p κ D k) κ.1

def borders (n : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table) :=
  tab 0 D.1 (border n p κ D)

theorem query_at (l : cut D k ≤ o) (e : o < cut D (k+1)) :
    query n p κ D k o = true ↔ p.2.2 < Mouth.mass p (P₀ o) := by
  simp [query,true_mass,l,e.not_ge]


end NR15.Fathom
