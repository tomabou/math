import NR15.Flag.MixFlat
import NR15.Flag.MixBin
/-! Linear-time gathering and deduplication of an arbitrary
family of lists and of its two-colour variant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Root.DNS
variable {A B D : Ids} {x : ι → Ids}


abbrev Batch := Ids × Mem Ids
def length (p : Batch × ℕ) := (p.1.2 p.2).1
def key (p : (Batch × ℕ) × ℕ) := (p.1.1.2 p.1.2).2 p.2
def gather (b : Batch) :=
  (Flatten.table Prod.fst length (fun _ => false) key (fun _ => false) b).1
def combine (b : Batch) := unique (gather b)
def tally (b : Batch) := ∑ i ∈ range b.1.1, ((b.2 (b.1.2 i)).1 + 1)

variable {b : Batch}
theorem mem_gather :
    i ∈ Tile.names (gather b) ↔ ∃ j ∈ Tile.names b.1, i ∈ Tile.names (b.2 j) := by
  rw [gather,Flatten.mem_table]
  simp only [Tile.names,mem_image,mem_range]
  rfl

theorem mem_combine :
    i ∈ Tile.names (combine b) ↔ ∃ j ∈ Tile.names b.1, i ∈ Tile.names (b.2 j) := by
  rw [combine,unique_names,mem_gather]

theorem tally_eq (b : Batch) : tally b = (gather b).1 + b.1.1 := by
  rw [gather,Flatten.table,Flatten.size_built,tally,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  rfl

theorem tally_image (b : Batch) (q : simple b.1) :
    tally b = ∑ j ∈ Tile.names b.1, ((b.2 j).1 + 1) :=
  by rw [Tile.names,sum_image q];rfl

theorem combine_simple (b : Batch) : simple (combine b) := unique_simple _

theorem combine_le (b : Batch) : (combine b).1 ≤ tally b := by
  rw [tally_eq]
  exact (unique_le _).trans (Nat.le_add_right ..)

variable {u : ι → Batch} (h₀ : Budget T) (w : ∀ i, (tally (u i):ℝ) ≤ T i)
include h₀ w

theorem gather_paid : Paid F u (gather ∘ u) T :=
  (Flatten.paid (c:=Prod.fst) (d:=length)
    (z:=fun _ => false) (e:=key) (v:=fun _ => false)
    Fixed.var.fst (by circuit) (Fixed.bit false) (by circuit)
    (Fixed.bit false) h₀ w).fst

theorem combine_paid : Paid F u (combine ∘ u) T :=
  (gather_paid h₀ w).seq (unique_paid h₀ (fun i =>
    (Nat.cast_le.mpr (show (gather (u i)).1 ≤ tally (u i) by rw [tally_eq];omega)).trans (w i)))

omit h₀ w
variable {s₁ s₂ : ι → Shelf}

theorem union_paid (h : Budget T)
    (x : ∀ i c, ((get (s₁ i) c).1:ℝ) ≤ T i)
    (y : ∀ i c, ((get (s₂ i) c).1:ℝ) ≤ T i) :
    Paid F (fun i => (s₁ i,s₂ i)) (fun i => union (s₁ i) (s₂ i)) T := by
  have p := (Fixed.var (X:=Shelf × Shelf) (F:=F)).paid (fun i => (s₁ i,s₂ i)) h
  exact ((p.fst.fst.pair p.snd.fst).seq (together_paid h
      (fun i => x i false) (fun i => y i false))).pair
    ((p.fst.snd.pair p.snd.snd).seq (together_paid h (fun i => x i true) (fun i => y i true)))

end NR15.Flag.Aux.Mix
