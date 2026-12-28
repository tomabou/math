import GMP.Near.Bins.Counts

/-!
# One immutable array of bucket endpoints
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Near.Radix

def digits (f : ℕ → ℕ) (i : ℕ) := ret (f i)

def Fits (n B : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < B

structure Index (n B : ℕ) (f : ℕ → ℕ) (a : Array ℕ) : Prop where
  fit : Fits n B f
  get : ∀ u, u ≤ B → load a u = offset (digits f) n u

structure Grouped (n B : ℕ) (f : ℕ → ℕ) (a : Groups) : Prop where
  index : Index n B f a.1
  perm : Permutation n a.2
  order : Ordered n a.2 (digits f)

variable {n B i j u : ℕ} {f : ℕ → ℕ} {a r : Array ℕ} {g : Groups}

theorem Index.zero (h : Index n B f a) : load a 0 = 0 := by
  rw [h.get _ (Nat.zero_le _),offset,Buckets.offset_zero]

theorem Index.top (h : Index n B f a) : load a B = n := by
  rw [h.get _ le_rfl,offset,Buckets.offset_top,List.length_range]
  exact fun x hx => h.fit x (List.mem_range.mp hx)

theorem Index.mono (h : Index n B f a) (le : i ≤ j) (hj : j ≤ B) : load a i ≤ load a j := by
  rw [h.get _ (le.trans hj),h.get _ hj]
  exact Buckets.offset_mono _ _ le

theorem Index.bound (h : Index n B f a) (le : i ≤ B) : load a i ≤ n :=
  (h.mono le le_rfl).trans_eq h.top

theorem Index.interval (h : Index n B f a) (p : Permutation n r)
    (inc : Ordered n r (digits f)) (hu : u < B) (hi : i < n) :
    load a u ≤ i ∧ i < load a (u+1) ↔ f (load r i) = u := by
  rw [h.get _ hu.le,h.get _ hu]
  exact position_iff p inc hi

theorem Index.inside (h : Index n B f a) (p : Permutation n r)
    (inc : Ordered n r (digits f)) (hi : i < n) :
    load a (f i) ≤ position r i ∧ position r i < load a (f i+1) := by
  exact (h.interval p inc (h.fit _ hi) (p.pos_lt hi)).mpr (congrArg f (p.get_pos hi))

theorem Grouped.inside (h : Grouped n B f g) (hi : i < n) :
    load g.1 (f i) ≤ position g.2 i ∧ position g.2 i < load g.1 (f i+1) :=
  h.index.inside h.perm h.order hi

theorem Grouped.entry (h : Grouped n B f g) (hu : u < B)
    (lo : load g.1 u ≤ i) (hi : i < load g.1 (u+1)) :
    load g.2 i < n ∧ f (load g.2 i) = u := by
  have lt := hi.trans_le (h.index.bound hu)
  exact ⟨h.perm.valid _ lt,(h.index.interval h.perm h.order hu lt).mp ⟨lo,hi⟩⟩

variable {k : ℕ} {d : Digit}

theorem index_of_group (fit : Fits n B f)
    (eq : ∀ i, (d i).1 = f i)
    (h : Shell.Grouped d (List.range n) (B+1) g) : Index n B f g.1 := by
  refine ⟨fit,?_⟩
  intro u hu
  rw [h.offsets.atDigit _ (Nat.lt_succ_of_le hu),offset]
  simp only [Buckets.offset,eq,digits,ret]
  rfl

theorem order_of_pass (h : Radix.Ordered n (priority f (· < ·)) r) :
    Ordered n r (digits f) := by
  intro i j ij hj
  rcases ij.eq_or_lt with rfl | lt
  · exact le_rfl
  exact (h.lt lt hj).elim Nat.le_of_lt (fun both => both.1.le)

def group (n B : ℕ) (d : Digit) :=
  Cost.bind (Cost.add B 1) fun b =>
  Cost.bind (tabulate n ret) fun a => Shell.group d a b

theorem group_spec (fit : Fits n B f) (eq : ∀ i, (d i).1 = f i)
    (price : ∀ i < n, (d i).2 ≤ k) :
    Grouped n B f (group n B d).1 ∧ (group n B d).2 ≤ 53+22*B+n*(3*k+43) := by
  obtain ⟨ids,cost⟩ := ids_spec n
  have v : Valid d (tabulate n ret).1 (B+1) k := by
    intro i hi
    rw [ids,List.mem_range] at hi
    exact ⟨(eq i).trans_lt (fit i hi |>.trans (Nat.lt_succ_self _)),price i hi⟩
  obtain ⟨g,pay⟩ := Shell.group_spec v
  rw [ids] at g
  have sorting := (Radix.start n).1.pass (
    show ∀ i < n, f i < B+1 from fun i hi => (fit i hi).trans (Nat.lt_succ_self _))
    (d := d) (fun i hi => ⟨eq i,price i hi⟩)
  refine ⟨⟨index_of_group fit eq g,sorting.1.perm,order_of_pass sorting.1⟩,?_⟩
  rw [← Array.length_toList,ids,List.length_range] at pay
  simp only [group,Cost.bind,Cost.add]
  rw [show 3*k+43=3*k+36+7 by omega,Nat.mul_add n (3*k+36)]
  omega

end GMP.Near.Bins
