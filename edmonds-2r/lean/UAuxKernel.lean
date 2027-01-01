import UAuxOps

/-! # A uniform solver for a promised nontrivial kernel

Elimination supplies the pivot columns and a padded inverse G. Scan the
indices for one outside the pivot list and compute the corresponding
column of I − G A. Its diagonal entry is one. No field elements other
than zero and one enter as constants.
-/

set_option autoImplicit false
open Matrix Fintype
namespace SymbolicRank.Uniform.FractionOps

variable {J K : Type} [Ix K] [DecidableEq K] {r : ℕ}

def outside (g : Fin r → K) : Job (Option K) :=
  Job.scan (fun j : K => do
    let free ← Job.every (fun i : Fin r => pure (decide (g i ≠ j)))
    pure (if free then some j else none))

variable [Ix J]

def nullColumn (A : Matrix J K Slot) (B : Matrix K J Slot) (j : K) : Job (K → Slot) := do
  let v ← Job.mv B (A.col j)
  Job.tab (fun i => Job.sub (if i = j then 1 else 0) (v i))

def kernel [DecidableEq J] (A : Matrix J K Slot) : Job (K → Slot) := do
  let z ← Job.elim A
  match ← outside z.g with
  | none => pure (fun _ => 0)
  | some j => nullColumn A z.inv j

variable {F : Type} [Field F] [Height F] [DecidableEq F]
    [Fintype K] [Fintype J] {s : Tape F} {N H L : ℕ}
    {A : Matrix J K Slot} {B : Matrix K J Slot} {M : Matrix J K F} {G : Matrix K J F}

theorem outside_checked (s : Tape F) {g : Fin r → K} (bound : r ≤ card K)
    (exists_free : ∃ j, j ∉ Set.range g) :
    Checks s (outside g) (seekFee (card K)) 0 (fun _ out =>
      match out with | some j => j ∉ Set.range g | none => False) := by
  unfold outside
  refine ((Checks.scan (s := s) (H := 0) (c := card (Fin r) * (0+12) + 2)
    (P := fun _ j => j ∉ Set.range g) (fail := fun j => j ∈ Set.range g) ?_).mono
      (seek_fee bound) le_rfl).map ?_
  · intro j t _
    refine (Checks.every (s := t) (P := fun i => g i ≠ j) (c := 0) (H := 0)
      ?_).bind' (d := 0) le_rfl le_rfl ?_
    · exact fun _ _ _ => Checks.done decide_eq_true_iff
    · intro u _ ok answer
      have eq : ok = true ↔ j ∉ Set.range g := by
        simpa only [Set.mem_range,not_exists] using answer
      refine Checks.done ?_
      cases ok
      · simpa using eq
      · exact eq.mp rfl
  · intro _ _ z res
    cases z with
    | some j => exact res
    | none =>
      obtain ⟨j,hj⟩ := exists_free
      exact hj (res j)

theorem nullColumn_checked (a : s.Mat A M H) (m : s.Mat B G L) (j : K)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (nullColumn A B j) (colFee (card J) (card K)) 0
      (fun t v => t.Vec v ((Elim.right M G).col j) 0) := by
  unfold nullColumn
  refine ((Checks.mv m (Pivoting.col a j)).flatHeight flat).bind'
    (d := card K * 18 + 2) le_rfl le_rfl ?_
  intro t _ z values
  refine ((Checks.vec (s := t) (v := (Elim.right M G).col j)
    (c := 6) (H := 1) (b := 1) ?_).flatHeight flat).map ?_
  · intro i u tu
    have eye : u.Val (if i = j then 1 else 0) ((1 : Matrix K K F) i j) 0 := by
      rw [Matrix.one_apply]
      split
      · exact u.one.flatHeight flat
      · exact u.zero.flatHeight flat
    exact Checks.sub eye (((values i).use tu).flatHeight flat)
  · exact fun _ _ _ out i => (out i).flatHeight flat

theorem kernel_checked [DecidableEq J] (a : s.Mat A M H)
    (nontriv : ∃ v, v ≠ 0 ∧ M *ᵥ v = 0)
    (hJ : card J ≤ N) (hK : card K ≤ N) (flat : ∀ z : F, ht z = 0) :
    Checks s (kernel A) (kernelFee N (card J) (card K)) 0
      (fun t out => ∃ v : K → F, t.Vec out v 0 ∧ v ≠ 0 ∧ M *ᵥ v = 0) := by
  unfold kernel
  refine ((Checks.elim a hJ hK).flatHeight flat).bind'
    (d := seekFee (card K) + colFee (card J) (card K)) le_rfl le_rfl ?_
  rintro t st z ⟨B,mat,valid,eq,_⟩
  refine (outside_checked t valid.cols (valid.missing nontriv)).bind'
    (d := colFee (card J) (card K)) le_rfl le_rfl ?_
  intro u tu opt free
  cases opt with
  | none => exact False.elim free
  | some j =>
    refine (nullColumn_checked (a.use (st.trans tu)) (mat.use tu) j flat).map ?_
    exact fun _ _ _ out => ⟨_,out,valid.null_col eq free⟩

end SymbolicRank.Uniform.FractionOps
