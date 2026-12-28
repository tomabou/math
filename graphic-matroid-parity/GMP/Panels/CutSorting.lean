import GMP.Panels.CutKeys

/-!
# Ordering and complexity of the three bounded sorts
-/

namespace GMP.Panels.Cuts.Setup

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode Ancestry

variable {a : Nodes} {L n i j : ℕ} {d : Digit} {l : List ℕ} {xs : Array ℕ}

theorem mem_bucket : i ∈ Buckets.bucket d l j ↔ i ∈ l ∧ (d i).1 = j := by
  simp [Buckets.bucket]

theorem mem_all : i ∈ Buckets.all d l n ↔ i ∈ l ∧ (d i).1 < n := by
  simp [Buckets.all,mem_bucket]
  tauto

def less (d : Digit) (r : ℕ → ℕ → Prop) (i j : ℕ) :=
  (d i).1 < (d j).1 ∨ ((d i).1 = (d j).1 ∧ r i j)

theorem sorted {r : ℕ → ℕ → Prop} (order : l.Pairwise r) (d : Digit) (n : ℕ) :
    (Buckets.all d l n).Pairwise (less d r) := by
  induction n with
  | zero => simp [Buckets.all]
  | succ n ih =>
    rw [Buckets.all_succ,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · have sub : (Buckets.bucket d l n).Pairwise r := order.filter _
      apply sub.imp_of_mem
      intro i j hi hj pair
      exact .inr ⟨(mem_bucket.mp hi).2.trans (mem_bucket.mp hj).2.symm,pair⟩
    · intro i hi j hj
      exact .inl ((mem_all.mp hi).2.trans_eq (mem_bucket.mp hj).2.symm)

def Enumeration (a : Nodes) (l : List ℕ) := ∀ i, i ∈ l ↔ i < a.size

theorem Enumeration.next (e : Enumeration a l) (h : ∀ i ∈ l, (d i).1 < n) :
    Enumeration a (Buckets.all d l n) := by
  intro i
  rw [mem_all,← e i]
  exact ⟨And.left,fun hi => ⟨hi,h _ hi⟩⟩

theorem pass_size {k : ℕ} (h : GMP.Reduction.ArrayCode.Valid d xs n k) :
    (pass d xs n).1.size = xs.size := by
  rw [← Array.length_toList,(pass_spec h).1,Buckets.all_length,
    Buckets.offset_top d _ (fun _ m => (h _ m).1),Array.length_toList]

def Ahead (a : Nodes) (i j : ℕ) :=
  (node a i).base < (node a j).base ∨
    ((node a i).base = (node a j).base ∧ (node a i).start ≤ (node a j).start)

theorem date_sorted (a : Nodes) (l : List ℕ) (L : ℕ) :
    (Buckets.all (atDate a) (Buckets.all (atStart a) l L) L).Pairwise (Ahead a) := by
  have all : l.Pairwise (fun _ _ => True) := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]
  have lex := sorted (sorted all (atStart a) L) (atDate a) L
  apply lex.imp
  intro i j h
  simp only [less,atDate_eq,atStart_eq,and_true] at h
  unfold Ahead
  omega

structure Directory (a : Nodes) (r : Groups) : Prop where
  source : ∃ l : List ℕ, Enumeration a l ∧ l.length = a.size ∧ l.Pairwise (Ahead a) ∧
    Grouped (atOwner a) l (a.size+1) r

structure Produced (a : Nodes) (l : List ℕ) (s : Slots) : Prop where
  eq : s.toList = l
  size : s.size = a.size
  items : Enumeration a l

theorem beginSort (a : Nodes) :
    let z := tabulate a.size ret
    Produced a (List.range a.size) z.1 ∧ z.2 ≤ 3+7*a.size := by
  obtain ⟨initial,pay⟩ := ids_spec a.size
  exact ⟨⟨initial,by rw [← Array.length_toList,initial,List.length_range],
    fun i => List.mem_range⟩,pay⟩

theorem reorder (h : Produced a l xs) (ok : ∀ i < a.size, (d i).1 < n ∧ (d i).2 ≤ 2) :
    let z := pass d xs n
    Produced a (Buckets.all d l n) z.1 ∧ z.2 ≤ 15+11*n+30*a.size := by
  have ready : GMP.Reduction.ArrayCode.Valid d xs n 2 := by
    intro i hi
    rw [h.eq] at hi
    exact ok i ((h.items i).mp hi)
  obtain ⟨sorted,pay⟩ := pass_spec ready
  rw [h.eq] at sorted
  rw [h.size] at pay
  exact ⟨⟨sorted,(pass_size ready).trans h.size,
    h.items.next fun i m => (ok i ((h.items i).mp m)).1⟩,by omega⟩

theorem finish (v : Valid a L) (h : Produced a l xs) (o : l.Pairwise (Ahead a)) :
    let z := group (atOwner a) xs (a.size+1)
    Directory a z.1 ∧ z.2 ≤ 47+73*a.size := by
  have valid : GMP.Reduction.ArrayCode.Valid (atOwner a) xs (a.size+1) 5 := by
    intro i hi
    rw [h.eq] at hi
    rw [atOwner_eq]
    split
    · exact ⟨Nat.lt_succ_self _,le_rfl⟩
    · rename_i e
      exact ⟨(v.owner i ⟨(h.items i).mp hi,e⟩).trans (Nat.lt_succ_self _),
        by change 4 ≤ 5; decide⟩
  obtain ⟨result,bound⟩ := group_spec valid
  rw [h.eq] at result
  rw [h.size] at bound
  have size : l.length = a.size := by rw [← h.eq,Array.length_toList,h.size]
  exact ⟨⟨l,h.items,size,o,result⟩,by omega⟩

theorem combine {X Y : Type} {p : X → Prop} {r : Y → Prop}
    {z : Run X} {f : X → Run Y} {b c : ℕ} (h : p z.1 ∧ z.2 ≤ b)
    (g : ∀ x, p x → r (f x).1 ∧ (f x).2 ≤ c) :
    r (Cost.bind z f).1 ∧ (Cost.bind z f).2 ≤ b+c+1 := by
  obtain ⟨good,pay⟩ := g _ h.1
  exact ⟨good,Nat.succ_le_succ (Nat.add_le_add h.2 pay)⟩

theorem events_spec (v : Valid a L) :
    let out := events a a.size L (a.size+1)
    Directory a out.1 ∧ out.2 ≤ 90 + 150*a.size + 22*L := by
  let f := fun ids => Cost.bind (pass (atStart a) ids L) fun left =>
    Cost.bind (pass (atDate a) left L) fun dated => group (atOwner a) dated (a.size+1)
  have out : ∀ ids, Produced a (List.range a.size) ids →
      Directory a (f ids).1 ∧ (f ids).2 ≤
        15+11*L+30*a.size+(15+11*L+30*a.size+(47+73*a.size)+1)+1 := by
    intro ids h
    apply combine (p := Produced a _) (r := Directory a)
      (reorder (d := atStart a) h (fun _ hi => ⟨v.start _ hi,le_rfl⟩))
    intro left l
    apply combine (p := Produced a _) (r := Directory a)
      (reorder (d := atDate a) l (fun _ hi => ⟨v.base _ hi,le_rfl⟩))
    exact fun _ d => finish v d (date_sorted _ _ _)
  obtain ⟨result,bound⟩ := combine (p := Produced a (List.range a.size)) (r := Directory a)
    (f := f) (beginSort a) out
  exact ⟨result,bound.trans (by omega)⟩

end GMP.Panels.Cuts.Setup
