import GMP.Panels.Queue
import GMP.Panels.Toggle

/-!
# The order of scalar mask updates

The update routine traverses the committed trace from its source to its
center, handling the two sides in order. This is the list used for
registration and closure.
-/

namespace GMP.Panels.Commit

open Stack

variable {n : ℕ}

def gathered (p : List (Fin n × Fin n)) :=
  p.reverse.flatMap fun x => [x.1,x.2]

def play (l : Labels) (b : Mask) (xs : List (Fin n)) : Mask :=
  xs.foldl (fun c r => toggle l c r.val) b

theorem play_cons (l : Labels) (b : Mask) (r : Fin n) (xs : List (Fin n)) :
    play l b (r::xs) = play l (toggle l b r.val) xs := rfl

theorem play_gathered (l : Labels) (b : Mask) (p : List (Fin n × Fin n)) :
    applyPath l b p = play l b (gathered p) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    rw [applyPath,ih]
    simp only [play,gathered,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem gathered_trace (Z : Positions (Fin n)) (h : ℕ) :
    gathered (trace Z h) = (List.range (2*h)).map (slots Z) := by
  simp only [gathered,trace,List.map_reverse,List.reverse_reverse]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,ih,
      show 2*h.succ = 2*h+1+1 by omega,List.range_succ,List.range_succ,
      List.map_append,List.map_append,List.append_assoc]
    have a : slots Z (2*h) = (Z h).1 := by simp [slots]
    have b : slots Z (2*h+1) = (Z h).2 := by
      rw [slots,ite_eq_right (by omega),show (2*h+1)/2 = h by omega]
    simp [a,b]

theorem play_sequence (l : Labels) (b : Mask) (Z : Positions (Fin n)) (h : ℕ) :
    applyPath l b (trace Z (h+1)) = play l b (sequenceOf Z h) := by
  rw [play_gathered,gathered_trace,sequenceOf]

end GMP.Panels.Commit
