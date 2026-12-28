import GMP.Reduction.Array.Counts

/-!
# Stable relocation into the computed bucket intervals

The cursor of a digit is its start plus the number of occurrences among
the already processed labels. Its next write cannot overwrite any of the
occupied cells, including cells belonging to a different digit.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost Buckets

variable {d : Digit} {xs ys : List ℕ} {x n : ℕ}

private theorem bucket_mono (sub : List.Sublist ys xs) (d : Digit) (j : ℕ) :
    (bucket d ys j).length ≤ (bucket d xs j).length :=
  (sub.filter (fun x => (d x).1 == j)).length_le

private theorem after_last (sub : List.Sublist (ys ++ [x]) xs) (d : Digit) :
    (bucket d ys (d x).1).length < (bucket d xs (d x).1).length := by
  have le := bucket_mono sub d (d x).1
  rw [bucket_append,ite_eq_left rfl,List.length_append] at le
  exact le

/-- Every previously emitted label is retained at the correct scalar index. -/
def Written (d : Digit) (xs ys : List ℕ) (out : Array ℕ) : Prop :=
  ∀ j p, p < (bucket d ys j).length →
    out[offset d xs j + p]? = (bucket d ys j)[p]?

theorem Written.step {out : Array ℕ} (prior : Written d xs ys out)
    (len : out.size = xs.length) (sub : List.Sublist (ys ++ [x]) xs) :
    let i := (d x).1
    let pos := offset d xs i + (bucket d ys i).length
    Written d xs (ys ++ [x]) (out.setIfInBounds pos x) := by
  intro i pos j p hp
  have hi := after_last sub d
  have inside : pos < out.size := len.symm ▸ slot_lt d xs hi
  rw [Array.getElem?_setIfInBounds,bucket_append]
  rw [bucket_append,List.length_append] at hp
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left (show (d x).1 = i from rfl)]
    rw [ite_eq_left (show (d x).1 = i from rfl),List.length_singleton] at hp
    by_cases small : p < (bucket d ys i).length
    · rw [List.getElem?_append_left small,ite_eq_right (show pos ≠ _ by unfold pos; omega)]
      exact prior _ _ small
    · have same : p = (bucket d ys i).length := by omega
      rw [same,ite_eq_left (show pos = _ from rfl),ite_eq_left inside,
        List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
  · rw [ite_eq_right eq,List.append_nil]
    rw [ite_eq_right eq,List.length_nil,Nat.add_zero] at hp
    have small := hp.trans_le (bucket_mono ((List.sublist_append_left ys [x]).trans sub) d j)
    rw [ite_eq_right (slot_ne d xs eq hi small)]
    exact prior _ _ hp

theorem Written.finish {out : Array ℕ} (w : Written d xs xs out)
    (len : out.size = xs.length) (valid : ∀ x ∈ xs, (d x).1 < n) :
    out.toList = all d xs n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < offset d xs n
  · obtain ⟨i,_,p,hp,rfl,eq⟩ := locate d xs hj
    rw [Array.getElem?_toList,w _ _ hp,eq]
  · have top := offset_top d xs valid
    rw [List.getElem?_eq_none (by rw [Array.length_toList,len]; omega),
      List.getElem?_eq_none (by rw [all_length]; omega)]

/-- The two mutable arrays are the cursor table and the output labels. -/
def place (d : Digit) (src : Array ℕ) (i : ℕ) (p : Array ℕ × Array ℕ) :
    Run (Array ℕ × Array ℕ) :=
  Cost.bind (read src i 0) fun x =>
  Cost.bind (d x) fun j =>
  Cost.bind (read p.1 j 0) fun pos =>
  Cost.bind (add pos 1) fun next =>
  Cost.bind (write p.1 j next) fun cursor =>
  Cost.bind (write p.2 pos x) fun dst =>
  ret (cursor,dst)

theorem place_eq (d : Digit) (src : Array ℕ) (i : ℕ) (p : Array ℕ × Array ℕ) :
    let x := load src i
    let j := (d x).1
    let pos := load p.1 j
    place d src i p = ((p.1.setIfInBounds j (pos+1),p.2.setIfInBounds pos x),(d x).2+11) := by
  simp only [place,Cost.bind,Cost.read,Cost.add,Cost.write,ret,load,Prod.mk.injEq,true_and]
  omega

private structure Cursor (d : Digit) (xs ys : List ℕ) (n : ℕ)
    (p : Array ℕ × Array ℕ) : Prop where
  size : p.1.size = n
  length : p.2.size = xs.length
  next : ∀ j < n, load p.1 j = offset d xs j + (bucket d ys j).length
  content : Written d xs ys p.2

def scatter (d : Digit) (xs : Array ℕ) (start : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (size xs) fun m =>
  Cost.bind (alloc m 0) fun out =>
  Cost.bind (loop m (place d xs) (start,out)) fun result =>
  ret result.2

theorem scatter_spec {xs t : Array ℕ} {c : ℕ} (h : Valid d xs n c)
    (offsets : Offsets d xs.toList n t) :
    (scatter d xs t).1.toList = all d xs.toList n ∧
    (scatter d xs t).2 ≤ 6 + xs.size*(c+16) := by
  let P := fun i => Cursor d xs.toList (xs.toList.take i) n
  have init : P 0 (t,Array.replicate xs.size 0) := by
    refine ⟨offsets.size,by simp,?_,?_⟩
    · intro j hj
      simpa only [List.take_zero,bucket,List.filter_nil,List.length_nil,Nat.add_zero]
        using offsets.atDigit j hj
    · simp [Written,bucket]
  have step (i : ℕ) (hi : i < xs.size) p (hp : P i p) :
      P (i+1) (place d xs i p).1 ∧ (place d xs i p).2 ≤ c+11 := by
    obtain ⟨lt,cost⟩ := h.atIndex hi
    rw [place_eq]
    dsimp only [P]
    rw [take_succ hi,hp.next _ lt]
    refine ⟨⟨Array.size_setIfInBounds.trans hp.size,
      Array.size_setIfInBounds.trans hp.length,?_,?_⟩,Nat.add_le_add_right cost _⟩
    · intro j hj
      rw [load_write _ _ _ _ (by rw [hp.size]; exact lt),hp.next j hj,
        bucket_append,List.length_append]
      split
      · next eq => rw [eq,List.length_singleton,Nat.add_assoc]
      · simp
    · exact hp.content.step hp.length (by rw [← take_succ hi]; exact List.take_sublist _ _)
  obtain ⟨ok,cost⟩ := loop_bound P init step
  unfold P at ok
  rw [← Array.length_toList (xs := xs),List.take_length,Array.length_toList] at ok
  refine ⟨ok.content.finish ok.length (fun x hx => (h x hx).1),?_⟩
  simp only [scatter,Cost.bind,alloc,size,ret]
  rw [show c+11+2 = c+13 by omega] at cost
  rw [show c+16 = (c+13)+3 by omega,Nat.mul_add xs.size (c+13)]
  omega

end GMP.Reduction.ArrayCode
