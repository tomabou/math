import GMP.Shell.Fill

/-!
# Stream compaction in increasing identifier order

The first pass counts the live records. The second allocates exactly this
many cells, then fills one cell per live record. Both passes evaluate the
charged liveness predicate.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

variable {A E F : Type} [Field F] [DecidableEq F]

def selected (f : Flag) (n : ℕ) := (List.range n).filter fun i => (f i).1

def countCell (f : Flag) (i j : ℕ) :=
  branch (f i) (fun _ => Cost.bind (Cost.add j 1) ret) (fun _ => ret j)

def emitCell (f : Flag) (g : Generator A) (i : ℕ) (z : ℕ × Array A) :=
  branch (f i) (fun _ =>
    Cost.bind (g i) fun v =>
    Cost.bind (Cost.add z.1 1) fun next =>
    Cost.bind (Cost.write z.2 z.1 v) fun a => ret (next,a))
    (fun _ => ret z)

def collect (d : A) (n : ℕ) (f : Flag) (g : Generator A) :=
  Cost.bind (loop n (countCell f) 0) fun len =>
  Cost.bind (alloc len d) fun a =>
  Cost.bind (loop n (emitCell f g) (0,a)) fun z => ret z.2

theorem selected_step (f : Flag) (n : ℕ) :
    selected f (n+1) = if (f n).1 then selected f n ++ [n] else selected f n := by
  rw [selected,List.range_succ,List.filter_append]
  cases test : (f n).1 <;> simp [test,selected]

theorem selected_length (f : Flag) (n : ℕ) : (selected f n).length ≤ n :=
  (List.length_filter_le _ _).trans_eq List.length_range

theorem selected_mono (f : Flag) {i j : ℕ} (h : i ≤ j) :
    (selected f i).length ≤ (selected f j).length := by
  apply monotone_nat_of_le_succ (f := fun k => (selected f k).length) _ h
  intro k
  rw [selected_step]
  split <;> simp

variable {f : Flag} {g : Generator A} {n c e : ℕ}

theorem count_spec (price : ∀ i < n, (f i).2 ≤ c) :
    (loop n (countCell f) 0).1 = (selected f n).length ∧
    (loop n (countCell f) 0).2 ≤ 1+n*(c+5) := by
  apply loop_bound (body := countCell f) (c := c+3)
    (fun i x => x = (selected f i).length) rfl
  intro i hi x hx
  have cost := price i hi
  rw [hx,countCell,branch,selected_step]
  cases (f i).1 <;> simp [ret,Cost.add,Cost.bind] <;> omega

structure Prefix (len : ℕ) (xs : List A) (z : ℕ × Array A) : Prop where
  size : z.2.size = len
  next : z.1 = xs.length
  content : ∀ i < xs.length, z.2[i]? = xs[i]?

theorem Prefix.append {len : ℕ} {xs : List A} {z : ℕ × Array A} (h : Prefix len xs z)
    (room : xs.length < len) (v : A) :
    Prefix len (xs++[v]) (z.1+1,z.2.setIfInBounds z.1 v) := by
  refine ⟨Array.size_setIfInBounds.trans h.size,by simp [h.next],?_⟩
  intro i hi
  simp only [Array.getElem?_setIfInBounds,h.next,h.size,room]
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt]
    simpa [lt.ne'] using h.content i lt
  simp only [List.length_append,List.length_singleton] at hi
  have eq : i = xs.length := by omega
  subst i
  rw [List.getElem?_append_right le_rfl]
  simp

theorem emit_spec (d : A) (price : ∀ i < n, (f i).2 ≤ c) (make : ∀ i < n, (g i).2 ≤ e) :
    let k := (selected f n).length
    let z := loop n (emitCell f g) (0,Array.replicate k d)
    z.1.2.toList = (selected f n).map (fun i => (g i).1) ∧
      z.2 ≤ 1+n*(c+e+8) := by
  let k := (selected f n).length
  let contents := fun i => (selected f i).map fun j => (g j).1
  let P := fun i => Prefix k (contents i)
  have init : P 0 (0,Array.replicate k d) :=
    ⟨Array.size_replicate,rfl,by simp [contents,selected]⟩
  have step (i) (hi : i < n) (z) (hz : P i z) :
      P (i+1) (emitCell f g i z).1 ∧ (emitCell f g i z).2 ≤ c+e+6 := by
    have fc := price _ hi
    have gc := make _ hi
    have le := selected_mono f hi
    rw [emitCell,branch]
    unfold P contents
    rw [selected_step] at le ⊢
    cases hit : (f i).1 with
    | false =>
      simp only [Bool.false_eq_true,ite_false,ret]
      exact ⟨hz,by omega⟩
    | true =>
      simp only [ite_true,List.map_append,List.map_cons,List.map_nil,
        Cost.bind,Cost.add,Cost.write,ret]
      have room : (contents i).length < k := by
        simp only [hit,ite_true,List.length_append,List.length_singleton] at le
        unfold contents k
        rw [List.length_map]
        exact le
      exact ⟨Prefix.append hz room _,by omega⟩
  obtain ⟨ok,cost⟩ := loop_bound P init step
  have sz : (contents n).length = k := by simp [contents,k]
  refine ⟨?_,cost⟩
  apply List.ext_getElem?
  intro i
  rw [Array.getElem?_toList]
  by_cases hi : i < k
  · exact ok.content i (by omega)
  rw [Array.getElem?_eq_none (by rw [ok.size]; omega),List.getElem?_eq_none]
  simpa [k] using Nat.le_of_not_gt hi

theorem collect_spec (d : A) (price : ∀ i < n, (f i).2 ≤ c) (make : ∀ i < n, (g i).2 ≤ e) :
    let z := collect d n f g
    z.1.toList = (selected f n).map (fun i => (g i).1) ∧
    z.2 ≤ 6+n*(c+c+e+16) := by
  obtain ⟨len,first⟩ := count_spec price
  obtain ⟨out,second⟩ := emit_spec d price make
  have small := selected_length f n
  simp only [collect,Cost.bind,ret,len,alloc]
  refine ⟨out,?_⟩
  rw [show c+c+e+16 = (c+5)+(c+e+8)+3 by omega,Nat.mul_add n _ 3,
    Nat.mul_add n (c+5)]
  omega

end GMP.Shell
