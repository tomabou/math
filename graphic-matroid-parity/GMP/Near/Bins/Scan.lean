import GMP.Near.Bins.Test

/-!
# Finding a split part by a bounded scan

Each threshold and owner require at most p comparisons of
endpoint pairs. Zero denotes no split, k+1 denotes part k.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def next (i : ℕ) (v : Probe) (k : ℕ) :=
  Cost.bind (selectFormula.run (v,i,k)) ret

def budget (v : Probe) := parts v.1.1

def search (v : Probe) := loop (budget v) (fun i => next i v) 0

theorem checkedNext : Checked Bit (fun z : ℕ × Probe × ℕ =>
    keep z.2.1 (next z.1 z.2.1 z.2.2)) := by
  have mv : Move Bit (fun v : (ℕ × Probe × ℕ) × ℕ => (v.1.2.1,v.2)) :=
    .split (.comp .snd .fst) .arg
  exact .bind (.input (.pair (.fst (.snd .arg)) (.pair (.fst .arg) (.snd (.snd .arg))))
    selectFormula.check) (.value mv)

theorem checkedSearch : Checked Bit (fun v => keep v (search v)) := by
  have view : View Bit budget := by unfold budget parts; certify_cost
  have run := checkedLoop (body := next) view checkedNext
  exact .input (.save .index (.lit .index 0)) run

def Legal (v : Probe) := Ready v.1.1 v.1.2 ∧ v.2.1 < owners v.1.1 ∧ v.2.2.1 < 4

def Found (v : Probe) (i x : ℕ) :=
  x ≤ i ∧ ∀ k < i, x = k+1 ↔ Splits v k

variable {v : Probe} {i j k : ℕ}

theorem uniq (h : Legal v) (a : Splits v i) (b : Splits v j) : i = j :=
  Split.unique a b h.1 h.2.2 h.2.1

theorem next_eq (i : ℕ) (v : Probe) (x : ℕ) :
    (next i v x).1 = if test (v,i) then i+1 else x := by
  simp only [next,Cost.bind,ret,selectFormula.value,select_eq]

theorem Found.advance (h : Found v i j) (ok : Legal v) :
    Found v (i+1) (next i v j).1 := by
  have le := h.1
  rw [next_eq]
  split
  next yes =>
    have hit := (test_eq v i).mp yes
    refine ⟨le_rfl,?_⟩
    intro k _
    constructor
    · intro eq
      rwa [← Nat.succ.inj eq]
    intro m
    rw [uniq ok hit m]
  next no =>
    refine ⟨le.trans (Nat.le_succ _),?_⟩
    intro k lt
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|small
    · exact iff_of_false (by omega) (mt (test_eq _ _).mpr no)
    exact h.2 k small

theorem search_spec : ∃ C, ∀ v, Legal v →
    Found v (budget v) (search v).1 ∧ (search v).2 ≤ C*(budget v+1) := by
  obtain ⟨C,cost⟩ := selectFormula.bounded
  refine ⟨C+3,?_⟩
  intro v ok
  have start : Found v 0 0 := ⟨le_rfl,by simp⟩
  have step (i) (_ : i < budget v) (x : ℕ) (h : Found v i x) :
      Found v (i+1) (next i v x).1 ∧ (next i v x).2 ≤ C+1 := by
    have := cost (v,i,x)
    exact ⟨h.advance ok,by simp only [next,Cost.bind,ret]; omega⟩
  obtain ⟨valid,time⟩ := loop_bound (Found v) start step
  refine ⟨valid,?_⟩
  unfold search
  rw [Nat.mul_succ,Nat.mul_comm (C+3)]
  exact time.trans (by rw [show C+1+2=C+3 by omega]; omega)

end GMP.Near.Bins
