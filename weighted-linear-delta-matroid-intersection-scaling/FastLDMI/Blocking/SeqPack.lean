import FastLDMI.Blocking.SeqRun

/-! Finite counters and list-to-array conversion. A preallocated array
owns exactly as many initially unused cells as there are list elements.
A push reads the length, writes one cell and increments the length. -/
namespace FastLDMI.Blocking.Emit.Seq
open MM Forest
variable {A B C X : Type} {N P T : ℕ}


def reverseLoop (N : ℕ) : (j : ℕ) → j ≤ N → List (Fin N) → Result (List (Fin N))
  | 0,_,v => ⟨v,1+1⟩
  | j+1,h,v =>
    let r := reverseLoop N j (Nat.le_of_succ_le h) (⟨j,h⟩::v)
    ⟨r.value,1+1+3+1+r.cost⟩

theorem reverseLoop_spec {j : ℕ} (h : j ≤ N) (v : List (Fin N)) :
    (reverseLoop N j h v).value.map Fin.val = List.range j ++ v.map Fin.val ∧
    (reverseLoop N j h v).cost = 2+6*j := by
  induction j generalizing v with
  | zero => simp [reverseLoop]
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_succ_le h) (⟨j,h⟩::v)
    simp only [reverseLoop,a,b,List.range_succ,List.append_assoc,List.singleton_append,
      List.map_cons]
    exact ⟨trivial,by omega⟩

theorem map_fin (N : ℕ) : (List.finRange N).map Fin.val = List.range N := by
  induction N with
  | zero => rfl
  | succ j ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.range_succ]
    exact congrArg (· ++ [j]) ih

theorem reflect {l r : List (Fin N)} (e : l.map Fin.val = r.map Fin.val) : l = r := by
  induction l generalizing r with
  | nil => simpa using e.symm
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      exact congrArg₂ List.cons (Fin.ext (List.cons.inj e).1) (ih (List.cons.inj e).2)

def all (N : ℕ) : Result (List (Fin N)) :=
  let r := reverseLoop N N le_rfl []
  ⟨r.value,1+1+1+r.cost⟩

theorem all_eq (N : ℕ) : all N = ⟨List.finRange N,5+6*N⟩ := by
  obtain ⟨e,h⟩ := reverseLoop_spec (N:=N) le_rfl []
  simp only [all,h,Result.mk.injEq]
  refine ⟨reflect ?_,by omega⟩
  simp [e]

def range (N : ℕ) : Result (List ℕ) :=
  let r := all N
  let s := maps (fun i => (⟨i.val,1⟩ : Result ℕ)) r.value
  ⟨s.value,1+r.cost+1+s.cost⟩

theorem range_spec (N : ℕ) : (range N).value = List.range N ∧ (range N).cost ≤ 10+16*N := by
  obtain ⟨a,b⟩ := maps_le (T:=1) (fun i => ⟨i.val,1⟩) (List.finRange N) Fin.val
    (fun _ => rfl) (fun _ => le_rfl)
  simp only [range,all_eq,a,map_fin]
  rw [List.length_finRange] at b
  exact ⟨trivial,by omega⟩

def writeLoop : List A → Array A → Result (Array A)
  | [],a => ⟨a,2+1⟩
  | i::L,a =>
    let r := writeLoop L (a.push i)
    ⟨r.value,2+2+1+1+1+1+2+r.cost⟩

theorem writeLoop_spec (L : List A) (a : Array A) :
    (writeLoop L a).value.toList = a.toList ++ L ∧ (writeLoop L a).cost = 3+10*L.length := by
  induction L generalizing a with
  | nil => simp [writeLoop]
  | cons i L ih =>
    obtain ⟨k,m⟩ := ih (a.push i)
    simp only [writeLoop,k,m,Array.toList_push,List.append_assoc,List.singleton_append,
      List.length_cons]
    exact ⟨trivial,by omega⟩

def pack (L : List A) : Result (Array A) :=
  let n := count L
  let r := writeLoop L (Array.mkEmpty n.value)
  ⟨r.value,1+n.cost+2+2+r.cost⟩

theorem pack_spec (L : List A) : (pack L).value.toList = L ∧ (pack L).cost = 11+15*L.length := by
  obtain ⟨a,b⟩ := writeLoop_spec L (Array.mkEmpty L.length)
  simp only [pack,count_eq,b,a]
  exact ⟨rfl,by omega⟩

theorem pack_read (L : List A) (j : ℕ) : (pack L).value[j]? = L[j]? := by
  rw [← Array.getElem?_toList,(pack_spec L).1]

theorem pack_get (L : List A) (i : Fin L.length) :
    (pack L).value[i.val]? = some (L.get i) := by simp [pack_read]

end FastLDMI.Blocking.Emit.Seq
