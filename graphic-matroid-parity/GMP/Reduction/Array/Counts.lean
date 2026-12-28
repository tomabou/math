import GMP.Reduction.Array.Base

/-!
# Charged histogram and in-place exclusive prefix scan

Only scalar positions are updated. The first loop counts labels by digit.
The second overwrites counts with the start addresses of their buckets.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost Buckets

def Valid (d : Digit) (xs : Array ℕ) (n c : ℕ) : Prop :=
  ∀ x ∈ xs.toList, (d x).1 < n ∧ (d x).2 ≤ c

theorem Valid.atIndex {d : Digit} {xs : Array ℕ} {n c : ℕ} (h : Valid d xs n c)
    {i : ℕ} (hi : i < xs.size) :
    (d (load xs i)).1 < n ∧ (d (load xs i)).2 ≤ c := by
  apply h
  exact List.mem_of_getElem? (get_load xs i hi)

theorem bucket_append (d : Digit) (xs : List ℕ) (x j : ℕ) :
    bucket d (xs ++ [x]) j = bucket d xs j ++ if (d x).1 = j then [x] else [] := by
  simp [bucket,List.filter_append,List.filter_cons]

/-- One scalar read of the source, a digit computation, a counter read,
an addition and a counter write. -/
def bump (d : Digit) (src : Array ℕ) (i : ℕ) (t : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (read src i 0) fun x =>
  Cost.bind (d x) fun j =>
  Cost.bind (read t j 0) fun w =>
  Cost.bind (add w 1) fun u =>
  write t j u

theorem bump_eq (d : Digit) (src : Array ℕ) (i : ℕ) (t : Array ℕ) :
    let x := load src i
    let j := (d x).1
    bump d src i t = (t.setIfInBounds j (load t j + 1),(d x).2 + 8) := by
  simp only [bump,Cost.bind,Cost.read,Cost.add,Cost.write,load,Prod.mk.injEq,true_and]
  omega

def histogram (d : Digit) (xs : Array ℕ) (n : ℕ) : Run (Array ℕ) :=
  Cost.bind (alloc n 0) fun t =>
  Cost.bind (size xs) fun m => loop m (bump d xs) t

structure Counts (d : Digit) (xs : List ℕ) (n : ℕ) (t : Array ℕ) : Prop where
  size : t.size = n
  atDigit : ∀ j < n, load t j = (bucket d xs j).length

theorem histogram_spec {d : Digit} {xs : Array ℕ} {n c : ℕ} (h : Valid d xs n c) :
    Counts d xs.toList n (histogram d xs n).1 ∧
      (histogram d xs n).2 ≤ 5 + 3*n + xs.size*(c+10) := by
  let P := fun i => Counts d (xs.toList.take i) n
  have init : P 0 (Array.replicate n 0) :=
    ⟨Array.size_replicate, fun _ _ => load_replicate _ _⟩
  have step (i : ℕ) (hi : i < xs.size) (t : Array ℕ) (ht : P i t) :
      P (i+1) (bump d xs i t).1 ∧ (bump d xs i t).2 ≤ c+8 := by
    obtain ⟨lt,price⟩ := h.atIndex hi
    rw [bump_eq]
    refine ⟨⟨Array.size_setIfInBounds.trans ht.size,?_⟩,Nat.add_le_add_right price _⟩
    intro j hj
    rw [load_write _ _ _ _ (by rw [ht.size]; exact lt),ht.atDigit j hj,take_succ hi,
      bucket_append,List.length_append]
    split
    · next eq => rw [eq,ht.atDigit _ hj]; rfl
    · simp
  obtain ⟨ok,cost⟩ := loop_bound P init step
  unfold P at ok
  rw [← Array.length_toList (xs := xs),List.take_length,Array.length_toList] at ok
  rw [show c+8+2 = c+10 by omega] at cost
  exact ⟨ok,by simp only [histogram,Cost.bind,alloc,size]; omega⟩

/-- The sum register carries the left endpoint of the current bucket. -/
def prefixStep (i : ℕ) (p : Array ℕ × ℕ) : Run (Array ℕ × ℕ) :=
  Cost.bind (read p.1 i 0) fun x =>
  Cost.bind (add p.2 x) fun total =>
  Cost.bind (write p.1 i p.2) fun t =>
  ret (t,total)

theorem prefixStep_eq (i : ℕ) (p : Array ℕ × ℕ) :
    prefixStep i p = ((p.1.setIfInBounds i p.2,p.2 + load p.1 i),6) := rfl

def prefixScan (n : ℕ) (t : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (loop n prefixStep (t,0)) fun p => ret p.1

structure Offsets (d : Digit) (xs : List ℕ) (n : ℕ) (t : Array ℕ) : Prop where
  size : t.size = n
  atDigit : ∀ j < n, load t j = offset d xs j

private structure Frontier (d : Digit) (xs : List ℕ) (n i : ℕ) (p : Array ℕ × ℕ) : Prop where
  size : p.1.size = n
  total : p.2 = offset d xs i
  before : ∀ j < i, load p.1 j = offset d xs j
  later : ∀ j, i ≤ j → j < n → load p.1 j = (bucket d xs j).length

theorem prefix_spec {d : Digit} {xs : List ℕ} {t : Array ℕ} {n : ℕ}
    (h : Counts d xs n t) :
    Offsets d xs n (prefixScan n t).1 ∧ (prefixScan n t).2 ≤ 2+n*8 := by
  have init : Frontier d xs n 0 (t,0) :=
    ⟨h.size,(offset_zero d xs).symm,by simp,fun j _ => h.atDigit j⟩
  have step (i : ℕ) (hi : i < n) (p) (hp : Frontier d xs n i p) :
      Frontier d xs n (i+1) (prefixStep i p).1 ∧ (prefixStep i p).2 ≤ 6 := by
    rw [prefixStep_eq]
    have lt : i < p.1.size := by rw [hp.size]; exact hi
    refine ⟨⟨Array.size_setIfInBounds.trans hp.size,?_,?_,?_⟩,le_rfl⟩
    · dsimp only
      rw [hp.total,hp.later _ le_rfl hi,offset_succ]
    · intro j hj
      rw [load_write _ _ _ _ lt]
      split
      · next he => rw [← he]; exact hp.total
      · exact hp.before j (by omega)
    · intro j hj hj'
      rw [load_write _ _ _ _ lt,ite_eq_right (by omega)]
      exact hp.later j (by omega) hj'
  obtain ⟨ok,cost⟩ := loop_bound (Frontier d xs n) init step
  exact ⟨⟨ok.size,ok.before⟩,by simp only [prefixScan,Cost.bind,ret]; omega⟩

end GMP.Reduction.ArrayCode
