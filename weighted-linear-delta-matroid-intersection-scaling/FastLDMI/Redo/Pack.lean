import FastLDMI.OrderTape.Number

/-! # Matrix copies and coordinate arrays for the two batched kernels -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V U I J K : Type} [DecidableEq V] [Field K] {n k : ℕ}

def slots (n : ℕ) : Axis (Fin n) := .fin n ⟨0,0,0,0⟩

@[simp] theorem slots_len (n : ℕ) : (slots n).len = n := by rw [Axis.length_eq,Fintype.card_fin]

omit [DecidableEq V] in
theorem size [Fintype V] (v : Axis V) (e : V ≃ Fin n) : v.len = n := by
  rw [Axis.length_eq,Fintype.card_congr e,Fintype.card_fin]

def reindex (d : Axis V) (p : V → I) (A : Matrix I I K) :=
  fill d d fun i j => do
    let a ← read p i
    let b ← read p j
    cell A a b

omit [DecidableEq V] [Field K] in
theorem reindex_val (d : Axis V) (p : V → I) (A : Matrix I I K) :
    (reindex d p A).val = A.submatrix p p := rfl

omit [DecidableEq V] [Field K] in
theorem reindex_le (d : Axis V) (p : V → I) (A : Matrix I I K) :
    (reindex d p A).time ≤ 6+d.len*(8+d.len*19) :=
  fill_time d d (n:=15) (fun _ _ => le_rfl)

def packRows (p : Fin n → V) (B : Matrix (Fin k) V K) :=
  fill (slots k) (slots n) fun i j => do
    let z ← read p j
    cell B i z

omit [DecidableEq V] [Field K] in
theorem packRows_val (p : Fin n → V) (B : Matrix (Fin k) V K) :
    (packRows p B).val = B.submatrix id p := rfl

omit [DecidableEq V] [Field K] in
theorem packRows_le (p : Fin n → V) (B : Matrix (Fin k) V K) :
    (packRows p B).time ≤ 6+k*(8+n*15) := by
  refine (fill_time (slots k) (slots n) (n:=11) ?_).trans (by rw [slots_len,slots_len])
  exact fun _ _ => le_rfl

def zones (p : Fin n → V) (s : Fin k → Event V K) :=
  tab (slots k) fun i => do
    let t ← read s i
    let c ← ref t.scope
    tab (slots n) fun j => do
      let a ← read p j
      bit c a

omit [Field K] in
theorem zones_val (e : V ≃ Fin n) (s : Fin k → Event V K) :
    (zones e.symm s).val = limits e s := rfl

omit [Field K] in
theorem zones_time (p : Fin n → V) (s : Fin k → Event V K) :
    (zones p s).time ≤ 4+k*(14+n*11) := by
  have h (i : Fin k) :
      (do let t ← read s i
          let c ← ref t.scope
          tab (slots n) fun j => do
            let a ← read p j
            bit c a).time ≤ 10+n*11 := by
    have l := tab_le (slots n) (p:=fun j => do let a ← read p j; bit (s i).scope a)
      (n:=7) (fun _ => le_rfl)
    rw [slots_len] at l
    simp only [bind_time,Pulse.read,ref_val,ref_time]
    simp only [Pulse.read] at l
    omega
  exact (tab_le (slots k) h).trans (by rw [slots_len]; linarith)

def sets (p : Fin n → V) (s : Fin k → Event V K) (D : Finset V) :=
  tab (slots k) fun i => tab (slots n) fun j => do
    let t ← read s i
    let c ← ref t.scope
    let a ← read p j
    let b ← bit c a
    test b (fun _ => bit D a) (fun _ => ref false)

omit [Field K] in
theorem sets_le (p : Fin n → V) (s : Fin k → Event V K) (D : Finset V) :
    (sets p s D).time ≤ 4+k*(8+n*23) := by
  unfold sets
  refine (tab_le (slots k) (n:=4+n*23) ?_).trans (by rw [slots_len]; linarith)
  intro i
  refine (tab_le (slots n) (n:=19) ?_).trans (by rw [slots_len])
  intro j
  simp only [bind_time,Pulse.read,ref_time,ref_val,bit,test_time]
  split <;> decide

def pack (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) := do
  let p ← ref e.symm
  let B ← reindex (slots n) p A
  let z ← sets p s D
  let f ← packRows p R
  ref (Odd.Problem.mk B z f)

omit [Field K] in
theorem pack_val (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) :
    (pack e A D s R).val = problem e A D s R := by
  simp only [pack,bind_val,ref_val,reindex_val,packRows_val,problem,sets,tab_val,Pulse.read,
    bit,test_val]
  congr 1
  ext; simp

omit [Field K] in
theorem pack_time (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) (h : k ≤ n) :
    (pack e A D s R).time ≤ 64*(n+1)^2 := by
  have a := reindex_le (slots n) e.symm A
  have b := sets_le e.symm s D
  have c := packRows_le e.symm R
  simp only [pack,bind_time,ref_time,ref_val,slots_len] at *
  nlinarith [Nat.mul_le_mul_right n h]

end
end FastLDMI.Redo
