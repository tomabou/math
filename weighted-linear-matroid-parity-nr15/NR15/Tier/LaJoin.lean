import NR15.Tier.HfPair
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {X : Type} {a : ι → X} {z g : ι → Book F} {f : ι → Mem ℕ}
  {v w : ι → Log.Pair F} {v₀ w₀ : ι → Ledger F}

theorem join_paid (p : Paid F a f T) (q : Paid F a z T) (r : Paid F a g T)
    (b : Budget T) (h : ∀ i, ((g i).1:ℝ) ≤ T i) :
    Paid F a (fun i => join (f i) (z i) (g i)) T := by
  let Y := Mem ℕ × Book F × Book F
  have l : Fixed F (fun x : Y => x.2.2.1) := by wireStep
  have m : Fixed F (fun x : Y => x.2.1) := by wireStep
  have s : Fixed F (fun x : (Y × ℕ) × Book F =>
    appendOne x.1.1.1 x.1.1.2.2 x.1.2 x.2) := by wireStep
  exact (p.pair (q.pair r)).seq (l.payScan m s _ b h)

theorem pair_paid (p : Paid F a f T) (q : Paid F a v T) (r : Paid F a w T)
    (b : Budget T) (h : ∀ i, ((w i).1.1:ℝ) ≤ T i ∧ ((w i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => pairUp (f i) (v i) (w i)) T :=
  (join_paid p q.fst r.fst b (fun i => (h i).1)).pair
    (join_paid p q.snd r.snd b (fun i => (h i).2))

def FitsBudget (z : Ledger F) (u : ℝ) :=
  ((z.1.1.1:ℝ) ≤ u ∧ (z.1.2.1:ℝ) ≤ u) ∧ ((z.2.1.1:ℝ) ≤ u ∧ (z.2.2.1:ℝ) ≤ u)

theorem ledger_paid (p : Paid F a f T) (q : Paid F a v₀ T) (r : Paid F a w₀ T)
    (b : Budget T) (h : ∀ i, FitsBudget (w₀ i) (T i)) :
    Paid F a (fun i => ledger (f i) (v₀ i) (w₀ i)) T :=
  (pair_paid p q.fst r.fst b (fun i => (h i).1)).pair
    (pair_paid p q.snd r.snd b (fun i => (h i).2))

end NR15.Log
