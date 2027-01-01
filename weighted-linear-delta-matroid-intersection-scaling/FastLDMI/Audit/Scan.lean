import FastLDMI.Arms.TJ.Seed.Check

/-!
The charged closed forms in TJ.Seed expand to these scalar loops.
Both Boolean reductions visit *every* input cell, even after the answer
is known.  The candidate replacing a site is represented by its pivot
and the existing zone handle. Its normal is the coordinate vector.
-/
open Matrix Finset LDMI
namespace FastLDMI.Audit.Scan
open Arms Arms.Dag Arms.Coordinates Arms.TJ

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]

def inner (B : Matrix V V K) (X : Site V K) (j : V) : List V → Measured Bool
  | [] => ⟨true,0⟩
  | i :: l =>
    let p := decide (X.normal i = 0)
    let q := decide (B i j ≠ 0)
    let z := inner B X j l
    ⟨(p || q) && z.result,steps [
      .read,.read,.jump,.read,.read,.jump,.jump,.write,.write,.read,.jump,.jump] + z.time⟩

omit [DecidableEq V] in
theorem inner_exact (B : Matrix V V K) (X : Site V K) (j : V) (l : List V) :
    inner B X j l =
      ⟨l.all (fun i => decide (X.normal i = 0 ∨ B i j ≠ 0)),l.length*12⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [inner,ih,steps,Nat.add_mul,Nat.add_comm]

def column (B : Matrix V V K) (X : Site V K) (l : List V) (j : V) : Measured Bool :=
  let t := inner B X j l
  ⟨decide (j ∉ X.zone) && t.result,steps [.read,.read,.jump,.write,.write]+t.time⟩

theorem column_exact (B : Matrix V V K) (X : Site V K) (l : List V) (j : V) :
    column B X l j = Seed.scan B X l j := by
  rw [column,inner_exact]
  rfl

def outer (B : Matrix V V K) (X : Site V K) (l : List V) : List V → Measured Bool
  | [] => ⟨false,0⟩
  | j :: t =>
    let z := column B X l j
    let r := outer B X l t
    ⟨z.result || r.result,steps [.read,.read,.jump,.write,.write] + z.time + r.time⟩

theorem outer_exact (B : Matrix V V K) (X : Site V K) (l t : List V) :
    outer B X l t =
      ⟨t.any (fun j => (Seed.scan B X l j).result),
        t.length*(5 + (Seed.scan B X l X.pivot).time)⟩ := by
  induction t with
  | nil => simp [outer]
  | cons j t ih =>
    have e : (Seed.scan B X l j).time = (Seed.scan B X l X.pivot).time := rfl
    simp only [outer,ih,column_exact,e,List.any_cons,List.length_cons,Nat.add_mul,
      Nat.one_mul]
    rw [Nat.add_comm _ (t.length*_)]
    rfl

def check (d : Axis V) (B : Matrix V V K) (s : Finset V) (X : Site V K) :
    Measured Bool :=
  let t := outer B X (order d X.zone) (order d s)
  ⟨t.result,steps [.read,.read,.write,.write] + t.time⟩

theorem check_exact (d : Axis V) (B : Matrix V V K) (s : Finset V) (X : Site V K) :
    check d B s X = Seed.check d B s X := by
  rw [check,outer_exact]
  rfl

def first (D : Finset V) (p : V) : List V → Measured V
  | [] => ⟨p,0⟩
  | i :: l =>
    let z := first D p l
    ⟨if i ∉ D then i else z.result,
      steps [.read,.read,.jump,.write,.read,.jump,.write,.read,.jump,.write,.write]+z.time⟩

theorem first_exact (D : Finset V) (p : V) (l : List V) :
    first D p l = ⟨(l.find? (fun i => decide (i ∉ D))).getD p,l.length*11⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases e : i ∈ D <;>
      simp [first,ih,e,steps,Nat.add_mul,Nat.add_comm]

def substitute (d : Axis V) (D : Finset V) (X : Site V K) : Measured (Site V K) :=
  let t := first D X.pivot (order d X.zone)
  ⟨singletonSite K X.zone t.result,
    steps [.read,.read,.jump,.jump,.write,.write,.read,.write,.write,.write] + t.time⟩

omit [DecidableEq K] in
theorem substitute_exact (d : Axis V) (D : Finset V) (X : Site V K) :
    substitute d D X = Seed.substitute d D X := by
  rw [substitute,first_exact]
  rfl

def normalize (d : Axis V) (B : Matrix V V K) (s D : Finset V) (X : Site V K) :=
  let p := check d B s X
  let q := substitute d D X
  (⟨if p.result then X else q.result,p.time+q.time+steps [.read,.read,.jump,.write]⟩ :
    Measured (Site V K))

theorem normalize_exact (d : Axis V) (B : Matrix V V K) (s D : Finset V) (X : Site V K) :
    normalize d B s D X = Seed.normalize d B s D X := by
  rw [normalize,check_exact,substitute_exact]
  rfl

end FastLDMI.Audit.Scan
