import FastLDMI.Odd.Base

/-!
# Charged scalar program for the terminal bordered systems

All matrix entries, omitted-column tests and entries of the chosen
kernel column are included. We use this single-demand branch only
at constant order.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}

abbrev Answer (K : Type) (d : ℕ) := (Fin d → K) × K

def Answers (A : Sq K d) (D : Flags d) (f : Fin d → K) (x : Answer K d) :=
  Border A (mask D) f x.1 x.2 ∧ (x.1 ≠ 0 ∨ x.2 ≠ 0)

def missing (b : Flags (d+1)) : List (Fin (d+1)) → Result (Fin (d+1))
  | [] => ⟨0,1+1+1⟩
  | i::xs =>
    let v := missing b xs
    ⟨if b i then v.value else i,1+1+1+v.cost+1+1+1+1⟩

theorem missing_cost (b : Flags (d+1)) (xs : List (Fin (d+1))) :
    (missing b xs).cost = 3+7*xs.length := by
  induction xs with
  | nil => simp [missing]
  | cons i xs ih => simp only [missing,ih,List.length_cons]; omega

theorem missing_ok (b : Flags (d+1)) (xs : List (Fin (d+1))) (h : ∃ i ∈ xs, b i = false) :
    b (missing b xs).value = false := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    cases e : b i
    · simp [missing,e]
    · simp only [missing,e,if_true]
      apply ih
      simpa [e] using h

/-- Both row and column are decoded at 0 or a successor. A unit row
requires a comparison. Others read a flag, a border entry or a
matrix cell. The code includes the test and all index handling. -/
def systemRun (A : Sq K d) (D : Flags d) (f : Fin d → K) : Result (Sq K (d+1)) :=
  let t := tabulate (Bound.given (d+1)) fun i => tabulate (Bound.given (d+1)) fun j =>
    ⟨system A D f i j,4+4+3+3+5+1⟩
  ⟨of t.value,t.cost⟩

def column (A B : Sq K d) (i : Fin d) :=
  tabulate (Bound.given d) fun j =>
    let v := addUp (Bound.given d) fun k => ⟨B j k * A k i,5+5+1⟩
    ⟨(if j=i then 1 else 0) - v.value,1+1+1+1+v.cost+1⟩

def unpack (x : Fin (d+1) → K) : Result (Answer K d) :=
  let z := tabulate (Bound.given d) fun i => ⟨x i.succ,1+1+1⟩
  ⟨(z.value,x 0),z.cost+1+1+1+2⟩

def systemCost (d : ℕ) := loopCost (d+1) (loopCost (d+1) 20)
def columnCost (d : ℕ) := loopCost d (4+loopCost d 11+1)
def unpackCost (d : ℕ) := loopCost d 3 + 1+1+1+2

theorem system_run (A : Sq K d) (D : Flags d) (f : Fin d → K) :
    systemRun A D f = ⟨system A D f,systemCost d⟩ := by
  simp only [systemRun,tabulate_uniform]; rfl

theorem column_run (A B : Sq K d) (i : Fin d) :
    column A B i = ⟨kernel A B i,columnCost d⟩ := by
  simp only [column,addUp_uniform,tabulate_uniform,total_eq]
  rfl

omit [Field K] in
theorem unpack_run (x : Fin (d+1) → K) :
    unpack x = ⟨(tail x,x 0),unpackCost d⟩ := by
  simp only [unpack,tabulate_uniform]; rfl

variable [DecidableEq K] {s : Seed}

def leaf (s : Seed) (A : Sq K d) (D : Flags d) (f : Fin d → K) : Result (Answer K d) :=
  let M := systemRun A D f
  let u := eliminate s M.value
  let h := missing u.value.2.1.2 (List.finRange (d+1))
  let k := column M.value u.value.1 h.value
  let w := unpack k.value
  ⟨w.value,1+M.cost+1+u.cost+3+h.cost+1+k.cost+1+w.cost⟩

def leafCost (s : Seed) (K : Type) [Field K] (d : ℕ) :=
  1+systemCost d+1+budget s K (d+1) (d+1) (depth (d+1) (d+1))+
    3+(3+7*(d+1))+1+columnCost (d+1)+1+unpackCost d

theorem leaf_ok (g : Good s) (h : BorderedLine A (mask D) f) :
    Answers A D f (leaf s A D f).value := by
  have b := eliminate_valid g (system A D f)
  have y := missing_ok _ (List.finRange (d+1)) (by simpa using omitted b (line_system h))
  obtain ⟨u,z⟩ := kernel_spec b y
  simp only [leaf,system_run,column_run,unpack_run]
  exact ⟨(system_null ..).mp z,tail_nonzero _ u⟩

theorem leaf_cost (g : Good s) (A : Sq K d) (D : Flags d) (f : Fin d → K) :
    (leaf s A D f).cost ≤ leafCost s K d := by
  simp only [leaf,system_run,column_run,unpack_run,missing_cost,List.length_finRange,leafCost]
  have := eliminate_le g (system A D f)
  omega

end
end FastLDMI.Odd
