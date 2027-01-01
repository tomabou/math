import FastLDMI.Blocking.FixedCells
import FastLDMI.Blocking.B0
import FastLDMI.HI.Code.Main

/-! The input of a fixed-table cardinality search has two kinds of axes, individually
selected terminals and paired nonterminals. Live terminals may be used at the next
stage. We materialize the matrix with dead terminal axes zeroed for the HI search. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


variable {x y : Axes T I}

def active (live : Finset T) : Axes T I → Bool
  | .inl i => decide (i ∈ live)
  | .inr _ => true

def prune (M : LDMI.Mat (Axes T I) K) (live : Finset T) : LDMI.Mat (Axes T I) K :=
  fun x y => if active live x && active live y then M x y else 0

theorem active_iff : active live x = true ↔ x ∈ axes live univ := by
  rcases x with x | (x | x) <;> simp [active, axes]

theorem prune_alt (h : Alt M) : Alt (prune M live) := by
  constructor
  · intro i
    simp [prune, h.1]
  · intro i j
    simp only [prune]
    rw [Bool.and_comm]
    split <;> simp [h.skew i j]

theorem active_of_mem (ht : t ⊆ live) (h : x ∈ axes t s) :
    active live x = true := by
  rcases x with x | (x | x)
  · simpa [active] using ht (show x ∈ t by simpa [axes] using h)
  · rfl
  · rfl

theorem prune_eq (ht : t ⊆ live) (hx : x ∈ axes t s) (hy : y ∈ axes t s) :
    prune M live x y = M x y := by
  simp [prune, active_of_mem ht hx, active_of_mem ht hy]

theorem prune_reg :
    Reg (prune M live) (axes t s) ↔ t ⊆ live ∧ Reg M (axes t s) := by
  constructor
  · intro h
    have ht : t ⊆ live := by
      intro i hi
      by_contra hdead
      have hn : Null (prune M live) (axes t s) (LDMI.basis (.inl i)) := by
        constructor
        · intro x hx
          exact if_neg (by rintro rfl; exact hx (mem_terminal.mpr hi))
        · intro x _
          rw [mv_basis]
          simp [prune,active,hdead]
      simpa [LDMI.basis] using h _ hn (.inl i)
    exact ⟨ht, h.congr fun _ hx _ hy => (prune_eq ht hx hy).symm⟩
  · rintro ⟨ht,h⟩
    exact h.congr fun _ hx _ hy => prune_eq ht hx hy

theorem prune_tight :
    (plain (prune M live) univ).tight t s ↔ (plain M live).tight t s := by
  simp only [plain_tight, Finset.subset_univ, true_and, prune_reg]

/-- Dense zeroing. We charge both coordinate tests, two live-mask reads,
the Boolean conjunction, a branch and the potential matrix read. -/
def materialize (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K)
    (live : Finset T) : Result (LDMI.Mat (Axes T I) K) :=
  AxisPivot.table (tt.sum (ii.sum ii)) (Cells.trim M live)

def width (T I : Type) [Fintype T] [Fintype I] : ℕ :=
  Fintype.card (Axes T I) + 1

def bankSize (T I : Type) [Fintype T] [Fintype I] : ℕ :=
  Fintype.card (HI.V T I (HI.Code.Bank I))

theorem width_eq : width T I = Fintype.card T + 2 * Fintype.card I + 1 := by
  simp only [width, Axes, Fintype.card_sum]
  omega

theorem bankSize_eq : bankSize T I = Fintype.card T + 6*Fintype.card I + 2 := by
  simp only [bankSize, HI.V, HI.Code.Bank, Fintype.card_sum, Fintype.card_fin]
  omega

theorem width_pos : 0 < width T I := Nat.succ_pos _

theorem bank_le : bankSize T I + 1 ≤ 3 * width T I := by
  rw [bankSize_eq, width_eq]
  omega

theorem materialize_spec :
    (materialize tt ii M live).value = prune M live ∧
    (materialize tt ii M live).cost ≤ 27 * (width T I)^2 := by
  have hx (x : Axes T I) : (Cells.active live x).value = active live x := by
    cases x <;> rfl
  have hv (x y) : (Cells.trim M live x y).value = prune M live x y := by
    simp only [Cells.trim,Cells.choose,Cells.conj,hx,prune]
    split <;> rfl
  have h := AxisPivot.table_spec (tt.sum (ii.sum ii)) _ _ hv
    (k:=7) (fun x y => (Cells.trim_cost M live x y).le)
  rw [Axis.length_eq] at h
  exact h

end
end FastLDMI.Blocking.Fixed
