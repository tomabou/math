import FastLDMI.Audit.DigitSteps.Loop

/-! # Loop outputs, one-cell writes and full Boolean scans -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


private theorem pushed (p : Fin m → Local B) (a : Array B) (is : List (Fin m)) :
    (is.foldl (fun u i => Mode.next .tab u (p i).value) a).toList =
      a.toList ++ is.map (fun i => (p i).value) := by
  induction is generalizing a with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih]
    simp [Mode.next]

/-- The array has room for every visit. For the next write, the current
length equals the cursor. -/
theorem prefix_size (p : Fin m → Local B) (i : Fin m) :
    (((List.finRange m).take i.val).foldl
      (fun a j => Mode.next .tab a (p j).value) (Array.emptyWithCapacity m)).size = i.val := by
  rw [← Array.length_toList,pushed]
  simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]

def packed (p : Fin m → Local B) :=
  walk .tab p 0 (Array.emptyWithCapacity m)

theorem packed_data (p : Fin m → Local B) :
    (packed p).value.toList = (List.finRange m).map (fun i => (p i).value) := by
  rw [packed,(all_visits .tab _ _).value,pushed]
  rfl

theorem packed_size (p : Fin m → Local B) :
    (packed p).value.size = m := by
  rw [← Array.length_toList,packed_data,List.length_map,List.length_finRange]

/-- Reserve uninitialized storage and publish the populated array by
reference. The function in the result is its direct addressing view. -/
def tabulate (p : Fin m → Local B) : Local (Fin m → B) :=
  let r := packed p
  ⟨fun i => r.value[i.val]'(by change i.val < (packed p).value.size; rw [packed_size]; exact i.isLt),
    [.reserve m,.zeroCursor] ++ r.log⟩

theorem tabulate_val (p : Fin m → Local B) (i : Fin m) :
    (tabulate p).value i = (p i).value := by
  simp only [tabulate,← Array.getElem_toList,packed_data,List.getElem_map,List.getElem_finRange]
  rfl

theorem tabulate_time (p : Fin m → Local B) :
    (tabulate p).cost = Code.visits m (fun i => (p i).cost) := by
  rw [← walk_time .tab p (Array.emptyWithCapacity m)]
  simp only [Local.cost,tabulate,List.length_append,List.length_cons,List.length_nil,packed]

def scan (p : Fin m → Local Bool) : Local Bool :=
  let r := walk .all p 0 true
  ⟨r.value,[.seed m,.zeroCursor] ++ r.log⟩

/-- This holds for every body, even if every returned bit is false. -/
theorem scan_visits (p : Fin m → Local Bool) :
    ∃ l, (scan p).log = [.seed m,.zeroCursor] ++ l ∧
      Visits .all p (List.finRange m) true (scan p).value l :=
  ⟨_,rfl,all_visits .all p true⟩

theorem scan_val (p : Fin m → Local Bool) :
    (scan p).value = scanAnd (fun i => (p i).value) :=
  (all_visits .all p true).value

theorem scan_time (p : Fin m → Local Bool) :
    (scan p).cost = Code.visits m (fun i => (p i).cost) := by
  rw [← walk_time .all p true]
  simp only [Local.cost,scan,List.length_append,List.length_cons,List.length_nil]

end FastLDMI.Scaling.DigitSteps
