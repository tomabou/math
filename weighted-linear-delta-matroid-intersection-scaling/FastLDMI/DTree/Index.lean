import FastLDMI.DTree.Refresh

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Dynamic finite axes

A child, the light alternatives, and the tagged union indexing a
working table need not be statically sized axes. An Index supplies
the concrete list for these cases. Its order is part of the data.
All scans and fills traverse that list once.
-/

structure Index (V : Type) where
  list : List V
  nodup : list.Nodup
  contains : ∀ i, i ∈ list

open Arms.Dag Blocking MM
namespace Index
variable {A : Type} {n m k : ℕ} {l : List V} {p : V → MM.Result A}


def ofAxis (a : Axis V) : Index V := ⟨a.indices,a.nodup,a.contains⟩

def len (d : Index V) := d.list.length

theorem complete (d : Index V) : d.list.toFinset = univ :=
  by ext i; simp [d.contains]

omit [DecidableEq V] in
theorem length (d : Index V) : d.len = Fintype.card V := by
  classical
  rw [len,← List.toFinset_card_of_nodup d.nodup,d.complete,card_univ]

def fill (d : Index V) (init : A) (f : V → Result A) :=
  let r := Emit.fillLoop f init d.list
  (⟨r.value,1+3+r.cost⟩ : Result (V → A))

omit [Fintype V] in
theorem fill_spec (d : Index V) (init : A) (f : V → Result A)
    (g : V → A) (v : ∀ i, (f i).value = g i) (h : ∀ i, (f i).cost ≤ n) :
    (fill d init f).value = g ∧ (fill d init f).cost ≤ 8+(7+n)*d.len := by
  obtain ⟨p,b⟩ := Emit.fillLoop_spec f init d.list h
  exact ⟨funext fun i => (p i (d.contains i)).trans (v i),by simp only [fill,len]; omega⟩

omit [Fintype V] in
theorem fillLoop_cost (l : List V) (init : A) (f : V → Result A) :
    (Emit.fillLoop f init l).cost = 4+7*l.length+(l.map (fun i => (f i).cost)).sum := by
  induction l with
  | nil => rfl
  | cons i l h =>
    simp only [Emit.fillLoop,h,List.map_cons,List.sum_cons,List.length_cons]
    omega

omit [Fintype V] in
theorem list_sum [AddCommMonoid A] (f : V → A) (n : l.Nodup) :
    ∑ i ∈ l.toFinset, f i = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l h =>
    obtain ⟨k,p⟩ := List.nodup_cons.mp n
    rw [List.toFinset_cons,sum_insert (by simpa using k),h p,List.map_cons,List.sum_cons]

theorem cost (d : Index V) (init : A) (f : V → Result A) :
    (fill d init f).cost = 8+7*d.len+∑ i, (f i).cost := by
  have s := list_sum (f:=fun i => (f i).cost) d.nodup
  rw [d.complete] at s
  simp only [fill,fillLoop_cost,len,s]
  omega

def accum (f : V → Result K) : List V → Result K
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | i :: l =>
    let x := f i
    let r := accum f l
    ⟨x.value + r.value,x.cost + r.cost + steps
      [.read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.add,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem accum_spec (f : V → Result K) (l : List V) (h : ∀ i, (f i).cost ≤ n) :
    (accum f l).value = (l.map fun i => (f i).value).sum ∧
      (accum f l).cost ≤ 3+(11+n)*l.length := by
  induction l with
  | nil => exact ⟨rfl,by simp [accum,steps]⟩
  | cons i l h' =>
    simp only [accum,List.map_cons,List.sum_cons,h'.1,steps,List.length_cons,List.length_nil]
    constructor
    · trivial
    have := h i
    rw [mul_add,mul_one]; omega

def total (d : Index V) (f : V → Result K) : Result K :=
  let x := accum f d.list
  ⟨x.value,x.cost + steps [.read,.read,.jump,.write]⟩

theorem total_spec (d : Index V) (f : V → Result K) (h : ∀ i, (f i).cost ≤ n) :
    (total d f).value = ∑ i, (f i).value ∧
      (total d f).cost ≤ 7+(11+n)*d.len := by
  have s := list_sum (f:=fun i => (f i).value) d.nodup
  rw [d.complete] at s
  obtain ⟨p,b⟩ := accum_spec f d.list h
  exact ⟨p.trans s.symm,by simp only [total,steps,List.length_cons,List.length_nil,len];omega⟩

end Index

end
end FastLDMI.DTree
