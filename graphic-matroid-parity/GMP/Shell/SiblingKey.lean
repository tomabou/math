import GMP.Shell.Groups

/-!
# Stable shell-sibling keys

All first-slot names are preceded by one header for each possible key.
A key corresponding to a zero copy consequently lists that copy first,
then eligible unit records in scan order. Key zero receives irrelevant
scan entries and is never queried.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Siblings := Groups

namespace Siblings

def sourceAt (s : Array ℕ) (n i : ℕ) :=
  branch (Cost.lt i n) (fun _ => ret i) (fun _ =>
    Cost.bind (Cost.sub i n) fun j =>
    Cost.bind (Cost.read s j 0) fun x =>
    Cost.bind (Cost.mul 2 x) fun y =>
    Cost.add n y)

def key (a : Array Meta) (n i : ℕ) :=
  branch (Cost.lt i n) (fun _ => ret i) (fun _ =>
    Cost.bind (Cost.sub i n) fun j =>
    Cost.bind (Cost.read a j Meta.blank) fun x =>
    branch (Cost.eq x.kind 3)
      (fun _ => branch (Cost.lt x.zeroId n) (fun _ => ret x.zeroId) (fun _ => ret 0))
      (fun _ => ret 0))

def itemAt (t : Array ℕ) (n i : ℕ) :=
  Cost.bind (Cost.read t i 0) fun x =>
  branch (Cost.lt x n) (fun _ => ret x) (fun _ => Cost.sub x n)

def source (s : Array ℕ) (n : ℕ) :=
  List.range n ++ (s.toList.map Meta.firstId).map (n+·)

def remove (n i : ℕ) := if i < n then i else i-n

def eligible (a : Array Meta) (g i : ℕ) :=
  (Meta.readAt a i).kind == 3 && (Meta.readAt a i).zeroId == g

def order (a : Array Meta) (s : Array ℕ) (g : ℕ) :=
  g :: (s.toList.map Meta.firstId).filter (eligible a g)

variable {n g : ℕ} {a : Array Meta} {s : Array ℕ}

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readSource : ReadDigit F (fun z : Array ℕ × ℕ => sourceAt z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

theorem readKey : ReadDigit F (fun z : Array Meta × ℕ => key z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

theorem readItem : ReadDigit F (fun z : Array ℕ × ℕ => itemAt z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

end Syntax

@[simp] theorem source_length (s : Array ℕ) (n : ℕ) :
    (source s n).length = n+s.size := by simp [source]

theorem source_spec (s : Array ℕ) (n : ℕ) :
    (tabulate (n+s.size) (sourceAt s n)).1.toList = source s n ∧
    (tabulate (n+s.size) (sourceAt s n)).2 ≤ 3+(n+s.size)*16 := by
  apply tabulate_list (c := 9) _ (source_length _ _)
  · intro i hi
    by_cases lt : i < n
    · rw [source,List.getElem?_append_left (by simpa using lt)]
      simp [sourceAt,branch,Cost.lt,ret,lt]
    have idx : i-n < s.size := by omega
    rw [source,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_range,List.getElem?_map,get_load _ _ idx,Option.map_some]
    simp [sourceAt,branch,Cost.lt,lt,Cost.bind,Cost.sub,Cost.read,Cost.mul,Cost.add,
      Meta.firstId,load]
  · intro i _
    by_cases lt : i < n <;>
      simp [sourceAt,branch,Cost.lt,lt,Cost.bind,Cost.sub,Cost.read,Cost.mul,Cost.add,ret]

theorem item_spec (t : Array ℕ) (n : ℕ) :
    (tabulate t.size (itemAt t n)).1.toList = t.toList.map (remove n) ∧
    (tabulate t.size (itemAt t n)).2 ≤ 3+t.size*12 := by
  apply tabulate_list (c := 5) _ (by simp)
  · intro i hi
    rw [List.getElem?_map,get_load _ _ hi,Option.map_some]
    by_cases lt : load t i < n <;> unfold load at lt <;>
      simp [itemAt,branch,Cost.lt,lt,Cost.bind,Cost.sub,Cost.read,ret,remove,load]
  · intro i _
    by_cases lt : load t i < n <;> unfold load at lt <;>
      simp [itemAt,branch,Cost.lt,lt,Cost.bind,Cost.sub,Cost.read,ret]

theorem key_spec (a : Array Meta) (pos : 0 < n) (i : ℕ) :
    (key a n i).1 < n ∧ (key a n i).2 ≤ 10 := by
  by_cases lt : i < n
  · simp [key,branch,Cost.lt,lt,ret]
  by_cases unit : (a[i-n]?.getD Meta.blank).kind = 3 <;>
    by_cases ok : (a[i-n]?.getD Meta.blank).zeroId < n <;>
    simp [key,branch,Cost.lt,lt,ret,Cost.bind,Cost.sub,Cost.read,Cost.eq,unit,ok,pos]

theorem key_header (a : Array Meta) {i : ℕ} (lt : i < n) : (key a n i).1 = i := by
  simp [key,branch,Cost.lt,lt,ret]

theorem key_unit (a : Array Meta) (hg : 0 < g) (lt : g < n) (i : ℕ) :
    ((key a n (n+i)).1 == g) = eligible a g i := by
  have ne : ¬ n+i < n := by omega
  have nz : ¬ 0 = g := by omega
  by_cases unit : (a[i]?.getD Meta.blank).kind = 3 <;>
    by_cases ok : (a[i]?.getD Meta.blank).zeroId < n <;>
    simp [key,branch,Cost.lt,ne,ret,Cost.bind,Cost.sub,Cost.read,Cost.eq,unit,ok,
      eligible,Meta.readAt,show (0 == g) = false by simp [nz]]
  exact fun eq => ok (eq ▸ lt)

theorem bucket (a : Array Meta) (s : Array ℕ) (hg : 0 < g) (lt : g < n) :
    (Buckets.bucket (key a n) (source s n) g).map (remove n) = order a s g := by
  have headers :
      (List.range n).filter (fun x => (key a n x).1 == g) = [g] := by
    rw [List.filter_congr (q := fun i => i == g)
      (fun x mem => by rw [key_header a (List.mem_range.mp mem)])]
    rw [List.filter_beq,List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr lt)]
    rfl
  have units : (fun i => (key a n i).1 == g) ∘ (n+·) = eligible a g := by
    funext i
    exact key_unit a hg lt i
  have untag : remove n ∘ (n+·) = id := by
    funext i
    simp [remove]
  rw [Buckets.bucket,source,List.filter_append,headers,List.filter_map,units,
    List.map_append,List.map_map,untag,List.map_id]
  simp [remove,lt,order]

end Siblings
end GMP.Shell
