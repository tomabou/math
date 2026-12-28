import GMP.Greedy.Step

/-!
# Checked greedy initialization

The input is preserved for the later table calls. The returned mask
is bit-for-bit the mask of the driver's mathematical greedy selection.
The proof covers arbitrary labels, including loops and duplications.
-/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode

def scan (x : GMP.Input) (m : ℕ) :=
  Cost.bind (start x.1) fun d =>
  Cost.bind (alloc m false) fun bits =>
  loop m (offer x.2) (d,bits)

def run (x : GMP.Input) :=
  Cost.bind (numPairs x.2) fun m =>
  Cost.bind (scan x m) fun s => ret s.2

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedScan :
    Checked F (fun z : GMP.Input × ℕ => keep z (scan z.1 z.2)) := by
  have init := checkedStart (F := F) (n := fun z : GMP.Input × ℕ => z.1.1) (.fst (.fst .arg))
  have fresh := Checked.extend (F := F) (n := fun z : (GMP.Input × ℕ) × Cells => z.1.2)
    .bit (.snd (.fst .arg)) (.lit .bit false)
  have sweep := checkedLoop (n := fun z : GMP.Input × ℕ => z.2)
    (body := fun i (z : GMP.Input × ℕ) => offer z.1.2 i) (.snd .arg)
    (checkedOffer (F := F) (edges := fun z : GMP.Input × ℕ => z.1.2) (.snd (.fst .arg)))
  exact Checked.pipe init (Checked.pipe fresh (.input .assoc sweep))

theorem checkedRun : Checked F (fun x => keep x (run x)) := by
  unfold run
  apply letKeep
  · exact .input (.snd .arg) exprNumPairs
  exact Checked.pipe checkedScan (.value (.split .fst .snd))

theorem checked : Checked F run := Checked.output checkedRun .snd

end Syntax

/-- The routine keeps the supplied graph in its live working tuple. -/
def routine : Routine (ZMod 2) GMP.Input (GMP.Input × Array Bool) :=
  ⟨fun x => keep x (run x),checkedRun⟩

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def seed : Finset (Fin m) :=
  Driver.greedy (Driver.Serial.test G.matrix) (List.finRange m) ∅

def through (i : ℕ) : Finset (Fin m) :=
  Driver.greedy (Driver.Serial.test G.matrix) ((List.finRange m).take i) ∅

theorem through_end : through G m = seed G := by
  rw [through,List.take_of_length_le List.length_finRange.le]
  rfl

theorem greedy_append (ps : List (Fin m)) (p : Fin m) (J : Finset (Fin m)) :
    Driver.greedy (Driver.Serial.test G.matrix) (ps ++ [p]) J =
      next G (Driver.greedy (Driver.Serial.test G.matrix) ps J) p := by
  induction ps generalizing J with
  | nil => rfl
  | cons q ps ih =>
    simp only [List.cons_append,Driver.greedy]
    exact ih _

theorem through_step {i : ℕ} (hi : i < m) :
    through G (i+1) = next G (through G i) ⟨i,hi⟩ := by
  unfold through
  rw [List.take_succ_eq_append_getElem (by simpa using hi),greedy_append]
  simp [List.getElem_finRange]

theorem through_lt {i : ℕ} (hi : i ≤ m) (p : Fin m) (hp : p ∈ through G i) :
    p.val < i := by
  induction i with
  | zero => simp [through,Driver.greedy] at hp
  | succ i ih =>
    rw [through_step G hi,next] at hp
    split at hp
    · rcases Finset.mem_insert.mp hp with rfl|old
      · exact Nat.lt_succ_self _
      · exact (ih (by omega) old).trans (Nat.lt_succ_self _)
    · exact (ih (by omega) hp).trans (Nat.lt_succ_self _)

theorem initial :
    Snapshot G (through G 0) ((start n).1,Array.replicate m false) := by
  have eq : through G 0 = ∅ := rfl
  rw [eq]
  refine ⟨?_,id,G.feasible_empty,?_,(start_spec n).1⟩
  · apply Array.ext (by simp)
    intro i hi hj
    simp [GMP.mask]
  · have empty : Instance.positions (∅ : Finset (Fin m)) = ∅ := by
      ext
      simp
    rw [empty]
    exact Components.empty G

theorem scan_spec :
    Snapshot G (seed G) (scan (GMP.encode G) m).1 ∧
    (scan (GMP.encode G) m).2 ≤ 10+10*n+94*m+28*m*Time.width n := by
  have step (i : ℕ) (hi : i < m) (s : Working) (h : Snapshot G (through G i) s) :
      Snapshot G (through G (i+1)) (offer (GMP.encode G).2 i s).1 ∧
      (offer (GMP.encode G).2 i s).2 ≤ 89+28*Time.width n := by
    rw [through_step G hi]
    exact h.offer (fun hp => Nat.lt_irrefl i (through_lt G hi.le ⟨i,hi⟩ hp))
  obtain ⟨ok,cost⟩ := loop_bound (fun i => Snapshot G (through G i)) (initial G) step
  rw [through_end] at ok
  have init := (start_spec n).2
  simp only [scan,Cost.bind,alloc,show (GMP.encode G).1 = n from rfl]
  refine ⟨ok,?_⟩
  calc
    _ ≤ (6+10*n) + ((1+3*m)+(1+m*(89+28*Time.width n+2))+1)+1 := by omega
    _ = _ := by ring

theorem lower : Lower G.matrix (seed G) 3 :=
  Driver.greedy_start (Driver.Serial.test_iff _)

/-- One checked run, its actual result, and a worst-case scalar bound. -/
theorem run_spec :
    (run (GMP.encode G)).1 = GMP.mask (seed G) ∧
    (run (GMP.encode G)).2 ≤ 15+10*n+94*m+28*m*Time.width n := by
  obtain ⟨ok,cost⟩ := scan_spec G
  have len : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  simp only [run,Cost.bind,len,ret]
  exact ⟨ok.1,by omega⟩

theorem routine_spec :
    (routine.run (GMP.encode G)).1 = (GMP.encode G,GMP.mask (seed G)) ∧
    Lower G.matrix (seed G) 3 ∧
    (routine.run (GMP.encode G)).2 ≤ 15+10*n+94*m+28*m*Time.width n := by
  obtain ⟨mask,cost⟩ := run_spec G
  exact ⟨Prod.ext rfl mask,lower G,cost⟩

theorem reduced_bound (hn : 0 < n) (hm : n ≤ 4*m) :
    ((run (GMP.encode G)).2 : ℝ) ≤ 177 * (m : ℝ) * Time.W n := by
  have b : (m : ℝ) ≤ m * Time.W n :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Time.W_one hn)
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have dims : (n : ℝ) ≤ 4*m := by exact_mod_cast hm
  have h := (Nat.cast_le (α := ℝ)).mpr (run_spec G).2
  push_cast at h
  unfold Time.W at *
  linarith only [h,dims,one,b]

end GMP.Greedy
