import FastLDMI.Unroll.Parent
import FastLDMI.Redo.Pack

/-! # Reading the nearest enclosing event by an indexed minimum -/
open Finset LDMI
namespace FastLDMI.Unroll.Number
open Arbor Pulse Redo
variable {V K : Type} [DecidableEq V] {k : ℕ}
  {s : Fin k → Event V K} {i : V}

def candidate (s : Fin k → Event V K) (t : ℕ) (i : V) (a : Fin k) := do
  let y ← read s a
  let c ← ref y.scope
  let b ← bit c i
  let u ← le t a.val
  test b (fun _ => test u (fun _ => ref a.castSucc) (fun _ => ref (Fin.last k)))
    (fun _ => ref (Fin.last k))

def lower (x y : Fin (k+1)) := do
  let b ← le x.val y.val
  test b (fun _ => ref x) (fun _ => ref y)

def find (s : Fin k → Event V K) (t : ℕ) (i : V) :=
  roll (slots k).indices (candidate s t i) (Fin.last k) lower

theorem candidate_val (s : Fin k → Event V K) (t : ℕ) (i : V) (a : Fin k) :
    (candidate s t i a).val = if a ∈ names s t i then a.castSucc else Fin.last k := by
  by_cases h : i ∈ (s a).scope <;>
    simp [candidate,mem_names,Pulse.read,bit,Pulse.le,test_val,h]

theorem lower_val (x y : Fin (k+1)) : (lower x y).val = min x y := by
  simp only [lower,bind_val,Pulse.le,test_val,ref_val,decide_eq_true_eq,min_def,Fin.le_def]

theorem find_le (s : Fin k → Event V K) (t : ℕ) (i : V) :
    (find s t i).time ≤ 3+k*33 := by
  have c (a : Fin k) : (candidate s t i a).time ≤ 19 := by
    simp only [candidate,bind_time,Pulse.read,ref_time,bit,Pulse.le,test_time,ite_self]
    split <;> decide
  have l (x y : Fin (k+1)) : (lower x y).time ≤ 7 := by
    simp only [lower,bind_time,Pulse.le,test_time,ref_time,ite_self]
    decide
  have h := roll_le (slots k).indices (Fin.last k) lower c l
  change _ ≤ 3+(slots k).len*32 at h
  rw [slots_len] at h
  exact h.trans (by omega)

theorem find_iff (s : Fin k → Event V K) (t : ℕ) (i : V) (x : Fin (k+1)) :
    x ≤ (find s t i).val ↔ ∀ a ∈ names s t i, x ≤ a.castSucc := by
  rw [find,roll_val]
  simp only [lower_val,candidate_val]
  have u : x ≤ Fin.last k := Fin.le_last _
  suffices ∀ l : List (Fin k),
      x ≤ l.foldr (fun a y =>
        min (if a ∈ names s t i then a.castSucc else Fin.last k) y) (Fin.last k) ↔
          ∀ a ∈ l, a ∈ names s t i → x ≤ a.castSucc by
    simpa only [(slots k).contains,true_implies] using this (slots k).indices
  intro l
  induction l with
  | nil => simp [u]
  | cons a l ih =>
    rw [List.foldr_cons,le_min_iff,ih]
    by_cases h : a ∈ names s t i <;> simp [-mem_names,h,u]

theorem find_val (s : Fin k → Event V K) (t : ℕ) (i : V) :
    (find s t i).val = startAt s t i := by
  apply le_antisymm
  · unfold startAt
    split
    next h => exact (find_iff _ _ _ _).mp le_rfl _ (min'_mem _ h)
    exact Fin.le_last _
  rw [find_iff]
  intro a h
  rw [startAt,dif_pos (show (names s t i).Nonempty from ⟨a,h⟩)]
  exact min'_le _ a h

def compute (d : Axis V) (s : Fin k → Event V K) := do
  let u ← tab d (find s 0)
  let p ← tab (slots k) fun a => do
    let x ← read s a
    let i ← ref x.hub
    let t ← plus a.val 1
    find s t i
  Pulse.join u p

theorem compute_val (d : Axis V) (s : Fin k → Event V K) :
    (compute d s).val = (place s,parent s) := by
  simp only [compute,bind_val,tab_val,find_val,Pulse.read,ref_val,plus,Pulse.join]
  rfl

theorem compute_time (d : Axis V) (s : Fin k → Event V K) (h : k ≤ d.len) :
    (compute d s).time ≤ 80*(d.len+1)^2 := by
  have u := tab_le d (find_le s 0)
  have p : (tab (slots k) fun a => do
      let x ← read s a
      let i ← ref x.hub
      let t ← plus a.val 1
      find s t i).time ≤ 4+k*(17+k*33) := by
    refine (tab_le _ (n:=13+k*33) ?_).trans (by rw [slots_len]; linarith)
    intro a
    simp only [bind_time,Pulse.read,ref_time,ref_val,plus]
    have := find_le s (a.val+1) (s a).hub
    omega
  simp only [compute,bind_time,Pulse.join] at *
  nlinarith [Nat.mul_le_mul_right d.len h,Nat.mul_le_mul h h]

end FastLDMI.Unroll.Number
