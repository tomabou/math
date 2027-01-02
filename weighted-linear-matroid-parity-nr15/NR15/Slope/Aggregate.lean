import NR15.Chain.Total
import NR15.Run.Seek
import NR15.Run.Iterate
import NR53.TieLabMidPencilSeat
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}

def bundle (g : Fin n → Fin n) (i : Fin n) := {j | g j = g i}

abbrev Batch := Mouth.Scale × ℕ × Mem ℕ
def deposit (p : Mouth.Scale) (w : Mem ℕ) (i : ℕ) (d : Mem ℕ) :=
  store d (w i) (d (w i) + Mouth.value p i)
def collect (p : Mouth.Scale) (w : Mem ℕ) : ℕ → Mem ℕ
  | 0 => fun _ => 0
  | i+1 => deposit p w i (collect p w i)

theorem collected (p : Mouth.Scale) (w : Mem ℕ) (k j : ℕ) :
    collect p w k j = ∑ i ∈ range k, if w i = j then Mouth.value p i else 0 := by
  induction k with
  | zero => simp [collect]
  | succ i h =>
    rw [collect,deposit,sum_range_succ]
    by_cases a : w i = j
    · rw [a];simp [store,h]
    simp [store,h,a,Ne.symm a]

theorem total (e : ∀ i : Fin n, w i.val = (g i).val) (p : Mouth.Scale) (i : Fin n) :
    collect p w n (w i.val) = Mouth.mass p (bundle g i) := by
  rw [collected,← Fin.sum_univ_eq_sum_range]
  let U : Finset (Fin n) := univ.filter fun j => g j = g i
  have eq : (bundle g i).toFinset = U := by ext; rw [Set.mem_toFinset,mem_filter];simp [bundle]
  rw [Mouth.mass,eq]
  unfold U
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp [e,Fin.val_inj]

theorem fixed_deposit :
    Fixed F (fun x : (Batch × ℕ) × Mem ℕ =>
      deposit x.1.1.1 x.1.1.2.2 x.1.2 x.2) := by
  unfold deposit Mouth.value
  simp only [two_mul]
  circuit

theorem paid_collect :
    Quick F (fun x : Batch => x.2.1) (fun x => collect x.1 x.2.2 x.2.1) :=
  Quick.loop (s:=fun x : Batch => collect x.1 x.2.2) (d:=fun _ => 0)
    (by circuit) (Quick.fixed _ (by simp only [collect]; circuit))
    (Quick.fixed _ fixed_deposit) (fun _ _ _ => rfl) (fun x => by simp)

end NR15.Slope
