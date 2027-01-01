import FastLDMI.Blocking.ProbeWork

/-! The row-selection routine, with all array reads, scalar tests and
list scans derived from the charged expression interpreter. -/

namespace FastLDMI.Blocking.Root
open MM

abbrev Duo (m : ℕ) := Fin m × Fin m

namespace Probe
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

def last (z : Probe K m) (a b : Fin m) : Result (Option (Duo m)) :=
  let x := thirdTest.find (z,a) (List.finRange m)
  match x.value with
  | none => ⟨none,2+1+x.cost+1+1+1⟩
  | some g =>
    let v := decidePair.run (z,a,b,g)
    ⟨some v.value,2+1+x.cost+1+1+1+6+v.cost+1+1⟩

def next (z : Probe K m) (a : Fin m) : Result (Option (Duo m)) :=
  let x := secondTest.find (z,a) (List.finRange m)
  match x.value with
  | none => ⟨none,2+1+x.cost+1+1+1⟩
  | some b =>
    let v := z.last a b
    ⟨v.value,2+1+x.cost+1+1+1+v.cost⟩

def run (z : Probe K m) : Result (Option (Duo m)) :=
  let x := firstTest.find z (List.finRange m)
  match x.value with
  | none => ⟨none,1+x.cost+1+1+1⟩
  | some a =>
    let v := z.next a
    ⟨v.value,1+x.cost+1+1+1+v.cost⟩

def rows (b : Buffer K m n k) (live : Flags m) (c : Colours m) (p q : Fin n) :
    Result (Option (Duo m)) :=
  let w := build.run (b,p,q)
  let y := run (live,c,w.value)
  ⟨y.value,4+w.cost+4+y.cost+1⟩

theorem run_val (z : Probe K m) :
    z.run.value = choose z.1 z.2.1 z.2.2 (List.finRange m) := by
  simp only [run,next,last,Term.find_val,Term.run_eq,firstTest_val,secondTest_val,thirdTest_val,
    decidePair_val,choose,seek]
  cases (List.finRange m).find? (fun i => decide (present z.1 z.2.2 i)) with
  | none => rfl
  | some a =>
    simp only
    cases (List.finRange m).find? (fun i => decide (other z.1 z.2.1 z.2.2 a i)) with
    | none => rfl
    | some b =>
      simp only
      cases (List.finRange m).find? (fun i => decide (fresh z.1 z.2.2 a i)) <;> rfl

theorem rows_val (b : Buffer K m n k) (live : Flags m) (c : Colours m) (p q : Fin n) :
    (rows b live c p q).value =
      choose live c (pairAt (Buffer.value b) p q) (List.finRange m) := by
  simp only [rows,Term.run_eq,build_val,run_val]

theorem last_le (z : Probe K m) (a b : Fin m) :
    (z.last a b).cost ≤ 98*(m+1)+164 := by
  have h := thirdTest.find_le (K := K) (z,a) (List.finRange m)
  rw [third_work,List.length_finRange] at h
  unfold last
  simp only [Term.run_eq,winner_work]
  split <;> simp only <;> omega

theorem next_le (z : Probe K m) (a : Fin m) :
    (z.next a).cost ≤ 193*(m+1)+170 := by
  have h := secondTest.find_le (K := K) (z,a) (List.finRange m)
  rw [second_work,List.length_finRange] at h
  unfold next
  simp only
  split
  · simp only; omega
  · next b _ => have := z.last_le a b; simp only; omega

theorem run_le (z : Probe K m) : z.run.cost ≤ 247*(m+1)+174 := by
  have h := firstTest.find_le (K := K) z (List.finRange m)
  rw [first_work,List.length_finRange] at h
  unfold run
  simp only
  split
  · simp only; omega
  · next a _ => have := z.next_le a; simp only; omega

theorem rows_le (b : Buffer K m n k) (live : Flags m) (c : Colours m) (p q : Fin n) :
    (rows b live c p q).cost ≤ 500*(m+1)*(k+1) := by
  simp only [rows,Term.run_eq,build_work]
  have h := run_le (live,c,build.val (b,p,q))
  nlinarith

end Probe
end FastLDMI.Blocking.Root
