import NR15.Flag.Ratio

/-! Number each non-empty consecutive run by its first local identifier.
The stack records the representative positions in chronological order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ratio
open NR53 NR15.Run NR15.Root DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {a : ι → ℕ × Mem F}
    {q : ℕ → F} {i j n : ℕ}

def stepIndex (q : Mem F) (i : ℕ) (x : Stack) : Stack :=
  if q i = 0 then x.push (i+1) else x
def sample (q : Mem F) (n : ℕ) :=
  scan (Stack.zero.push 0) (stepIndex q) n
def index (q : Mem F) (n : ℕ) : Stack := if n = 0 then Stack.zero else sample q (n-1)

structure Sorted (q : Mem F) (n : ℕ) (x : Stack) : Prop where
  bounds : ∀ i < x.1, x.2 i < n
  fixed : ∀ i < x.1, start q (x.2 i) = x.2 i
  increasing : ∀ i, i+1 < x.1 → x.2 i < x.2 (i+1)
  links : ∀ i, i+1 < x.1 → q (x.2 (i+1)-1) = 0 ∧ start q (x.2 (i+1)-1) = x.2 i
  first : 0 < n → 0 < x.1 ∧ x.2 0 = 0

structure Sampled (q : Mem F) (n : ℕ) (x : Stack) : Prop extends Sorted q (n+1) x where
  last : x.2 (x.1-1) = start q n

variable {x : Stack}

theorem Sampled.push (b : Sampled q n x) (z : q n = 0) :
    Sampled q (n+1) (x.push (n+1)) := by
  have p := b.first (Nat.succ_pos _)
  constructor
  · constructor
    · intro i u
      change i < x.1+1 at u
      by_cases h : i = x.1
      · subst i; simp [Stack.push]
      simpa [Stack.push,store_other _ _ h] using Nat.lt_succ_of_lt (b.bounds i (by omega))
    · intro i u
      change i < x.1+1 at u
      by_cases h : i = x.1
      · subst i; simp [Stack.push,start,z]
      simpa [Stack.push,store_other _ _ h] using b.fixed i (by omega)
    · intro i u
      change i+1 < x.1+1 at u
      have v : i ≠ x.1 := by omega
      by_cases h : i+1 = x.1
      · simpa [Stack.push,store_other _ _ v,h] using b.bounds i (by omega)
      simpa [Stack.push,store_other _ _ v,store_other _ _ h] using b.increasing i (by omega)
    · intro i u
      change i+1 < x.1+1 at u
      have v : i ≠ x.1 := by omega
      by_cases h : i+1 = x.1
      · have r : x.2 i = start q n := by simpa [← h] using b.last
        simp [Stack.push,store_other _ _ v,h,z,r]
      simpa [Stack.push,store_other _ _ v,store_other _ _ h] using b.links i (by omega)
    · intro _
      exact ⟨Nat.succ_pos _,(store_other _ _ (Ne.symm (Nat.ne_of_gt p.1))).trans p.2⟩
  simp [Stack.push,start,z]

theorem Sampled.keep (b : Sampled q n x) (z : q n ≠ 0) :
    Sampled q (n+1) x := by
  exact ⟨⟨fun i u => Nat.lt_succ_of_lt (b.bounds i u),b.fixed,b.increasing,b.links,
    fun _ => b.first (Nat.succ_pos _)⟩,by rw [b.last,start,ite_eq_right z]⟩

theorem sampled (q : Mem F) (n : ℕ) : Sampled q n (sample q n) := by
  induction n with
  | zero =>
    constructor
    · constructor <;> simp [sample,scan,Stack.push,Stack.zero,start]
    rfl
  | succ n ih =>
    change Sampled q (n+1) (stepIndex q n (sample q n))
    unfold stepIndex
    split
    next t => exact ih.push t
    next t => exact ih.keep t

theorem sorted (q : Mem F) (n : ℕ) : Sorted q n (index q n) := by
  cases n with
  | zero => constructor <;> simp [index,Stack.zero]
  | succ n => simpa [index] using (sampled q n).toSorted

end NR15.Flag.Ratio
