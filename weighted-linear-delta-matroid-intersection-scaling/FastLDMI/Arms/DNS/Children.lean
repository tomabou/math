import FastLDMI.Arms.DNS.Double
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Materialize the two ordered child lists

The arbitrary-order answer from the implication search is scattered
into a marked table. One pass over the current node preserves physical
order for both children. The denotation of a duplicate-free list as a
finite set involves no rearrangement of its stored addresses.
-/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}


def markList (l r : List V) : Measured (V → Bool) :=
  let a := DNS.scatter (fun _ => false) (fun _ => ⟨false,steps [.read,.write]⟩) l
  let b := DNS.scatter a.result (fun _ => ⟨true,steps [.read,.write]⟩) r
  ⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.write]⟩

theorem markList_time (l r : List V) :
    (markList l r).time ≤ 11+12*l.length+12*r.length := by
  let a := DNS.scatter (fun _ => false) (fun _ => ⟨false,steps [.read,.write]⟩) l
  have m : a.time ≤ 3+12*l.length := scatter_time _ _ _ (n := 2) (by intros;exact le_rfl)
  have n := scatter_time a.result (fun _ => ⟨true,steps [.read,.write]⟩) r
    (n := 2) (by intros;exact le_rfl)
  unfold a at *
  simp only [markList,steps,List.length_cons,List.length_nil] at *
  omega

theorem markList_at (l r : List V) (p : i ∈ l) :
    (markList l r).result i = decide (i ∈ r.toFinset) := by
  simp only [markList]
  by_cases t : i ∈ r
  · rw [scatter_at _ _ t];simp [t]
  rw [scatter_base _ _ t,scatter_at _ _ p];simp [t]

def partitionRows (f : V → Bool) : List V → Measured (List V × List V)
  | [] => ⟨([],[]),steps [.read,.jump,.write,.write]⟩
  | x :: l =>
    let a := partitionRows f l
    ⟨if f x then (x :: a.result.1,a.result.2) else (a.result.1,x :: a.result.2),
      a.time+steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.read,
        .write,.write,.add,.write,.write,.write]⟩

omit [DecidableEq V] in
theorem partitionRows_time (f : V → Bool) (l : List V) :
    (partitionRows f l).time = 4+16*l.length := by
  induction l <;> simp [partitionRows,steps, *]
  omega

omit [DecidableEq V] in
theorem partitionRows_eq (f g k : V → Bool) (l : List V)
    (p : ∀ i ∈ l, f i = g i) (q : ∀ i ∈ l, (!f i) = k i) :
    (partitionRows f l).result = (l.filter g,l.filter k) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e := ih (fun _ w => p _ (List.mem_cons_of_mem _ w))
      (fun _ w => q _ (List.mem_cons_of_mem _ w))
    cases y : f x <;> simp [partitionRows,e,← p x List.mem_cons_self,← q x List.mem_cons_self,y]

def ordered (l r : List V) : Measured (List V × List V) :=
  let m := markList l r
  let t := partitionRows m.result l
  ⟨if t.result.1.length ≤ t.result.2.length then t.result else t.result.swap,
   m.time+t.time+steps [.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.write,.write]⟩

theorem ordered_time (l r : List V) :
    (ordered l r).time ≤ 28+28*l.length+12*r.length := by
  have y := markList_time l r
  simp only [ordered,partitionRows_time,steps,List.length_cons,List.length_nil]
  omega

theorem ordered_result (d : Axis V) (a : r.toFinset ⊆ s) :
    (ordered (order d s) r).result =
      if r.toFinset.card ≤ (s \ r.toFinset).card then
        (order d r.toFinset,order d (s \ r.toFinset))
      else (order d (s \ r.toFinset),order d r.toFinset) := by
  have p := partitionRows_eq (markList (order d s) r).result (fun i => decide (i ∈ r.toFinset))
    (fun i => decide (i ∈ s \ r.toFinset)) (order d s)
    (fun _ y => markList_at _ _ y) (fun i e => by
       rw [markList_at _ _ e]
       simp [mem_order.mp e])
  rw [← order_filter d a,← order_filter d (sdiff_subset (s := s) (t := r.toFinset))] at p
  simp only [ordered,p,length_order,Prod.swap]

end FastLDMI.Arms.DNS
