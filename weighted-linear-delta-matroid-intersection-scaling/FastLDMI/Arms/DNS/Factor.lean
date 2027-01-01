import FastLDMI.Arms.DNS.Children
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Choosing and materializing a rank-one column

Only the left factor is used by the subsequent survey. The right
factor witnesses the cut and its nonzero normalization in the proof.
-/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}

variable [DecidableEq K]

def activeColumn (B : Matrix V V K) (j : V) : List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i :: l =>
    let a := activeColumn B j l
    ⟨decide (B i j ≠ 0) || a.result,
      a.time+steps [.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩

omit [DecidableEq V] in
theorem activeColumn_eq (B : Matrix V V K) (j : V) (l : List V) :
    (activeColumn B j l).result = true ↔ ∃ i ∈ l, B i j ≠ 0 := by
  induction l <;> simp [activeColumn, *]

omit [DecidableEq V] in
theorem activeColumn_time (B : Matrix V V K) (j : V) (l : List V) :
    (activeColumn B j l).time = 3+12*l.length := by
  induction l <;> simp [activeColumn,steps, *]
  omega

def column (B : Matrix V V K) (l : List V) : List V → Measured (Option V)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | j :: r =>
    let q := activeColumn B j l
    let t := column B l r
    ⟨if q.result then some j else t.result,
      q.time+t.time+steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write]⟩

omit [DecidableEq V] in
theorem column_time (B : Matrix V V K) (l r : List V) :
    (column B l r).time = 3+(14+12*l.length)*r.length := by
  induction r with
  | nil => simp [column,steps]
  | cons i r ih =>
    simp only [column,activeColumn_time,ih,steps,List.length_cons,List.length_nil,
      Nat.mul_succ _ r.length]
    omega

omit [DecidableEq V] in
theorem column_zero (h : (column B l r).result = none) :
    ∀ j ∈ r, ∀ i ∈ l, B i j = 0 := by
  induction r with
  | nil => simp
  | cons j r ih =>
    rw [column] at h
    split at h
    · contradiction
    next w =>
      rw [List.forall_mem_cons]
      refine ⟨?_,ih h⟩
      intro i y
      exact not_not.mp (fun b => w ((activeColumn_eq _ _ _).mpr ⟨i,y,b⟩))

omit [DecidableEq V] in
theorem column_active (h : (column B l r).result = some j) :
    j ∈ r ∧ ∃ i ∈ l, B i j ≠ 0 := by
  induction r with
  | nil => contradiction
  | cons x r ih =>
    rw [column] at h
    split at h
    next w =>
      have e : x = j := Option.some.inj h
      subst x
      exact ⟨List.mem_cons_self,(activeColumn_eq _ _ _).mp w⟩
    exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

def load (B : Matrix V V K) (x : Option V) (i : V) : Measured K :=
  ⟨match x with
    | none => 0
    | some j => B i j,steps [.read,.jump,.read,.read,.read,.write]⟩

def factor (B : Matrix V V K) (l r : List V) :=
  let a := column B l r
  let z := DNS.scatter (fun _ => 0) (load B a.result) l
  (⟨z.result,a.time+z.time+steps [.read,.jump,.read,.read,.jump,.write]⟩ : Measured (V → K))

theorem factor_time (B : Matrix V V K) (l r : List V) :
    (factor B l r).time ≤ 12+16*l.length+(14+12*l.length)*r.length := by
  have p := scatter_time (fun _ => 0) (load B (column B l r).result) l
    (n := 6) (by intros;exact le_rfl)
  simp only [factor,column_time,steps,List.length_cons,List.length_nil]
  omega

theorem factor_ok (z : Cross B s t f g) (w : t.Nonempty)
    (a : l.toFinset = s) (b : r.toFinset = t) :
    ∃ y, Cross B s t (factor B l r).result y ∧ ∃ j ∈ t, y j ≠ 0 := by
  have m (x) : x ∈ l ↔ x ∈ s := by rw [← List.mem_toFinset,a]
  have n (x) : x ∈ r ↔ x ∈ t := by rw [← List.mem_toFinset,b]
  simp only [factor]
  cases h : (column B l r).result with
  | none =>
    obtain ⟨j,u⟩ := w
    refine ⟨1,⟨z.disjoint,?_⟩,j,u,one_ne_zero⟩
    intro i y j v
    rw [scatter_at _ _ ((m i).mpr y),column_zero h j ((n j).mpr v) i ((m i).mpr y)]
    simp [load]
  | some k =>
    obtain ⟨q,i,v,y⟩ := column_active h
    have d := (n k).mp q
    have h₀ : g k ≠ 0 := fun x => y (by rw [z.entries _ ((m _).mp v) _ d,x,mul_zero])
    refine ⟨fun j => g j / g k,⟨z.disjoint,?_⟩,k,d,div_ne_zero h₀ h₀⟩
    intro i u j v
    rw [scatter_at _ _ ((m _).mpr u)]
    change B i j = B i k * (g j / g k)
    rw [z.entries _ u _ v,z.entries _ u _ d,mul_assoc,mul_div_cancel₀ _ h₀]

end FastLDMI.Arms.DNS
