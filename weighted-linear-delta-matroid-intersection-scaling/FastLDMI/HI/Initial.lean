import FastLDMI.HI.Survey

/-!
# The initial forest and the bank order

The axis enumeration fixes all tie breaks. Only the terminal prefix
is initially assigned, and each of its vertices is a singleton root.
-/
namespace FastLDMI.HI
open LDMI Finset Sum Ledger

structure Schedule (T I R : Type) where
  terminals : Axis T
  real : Axis I
  reserve : Axis R

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

def orderOf {U : Type} [DecidableEq U] (a : Axis U) (u : U) := a.indices.idxOf u

theorem orderOf_inj {U : Type} [DecidableEq U] (a : Axis U) :
    Function.Injective (orderOf a) := fun _ _ y => (List.idxOf_inj (a.contains _)).mp y

theorem orderOf_lt {U : Type} [DecidableEq U] [Fintype U] (a : Axis U) (i : U) :
    orderOf a i < Fintype.card U := by
  rw [← a.length_eq]
  exact List.idxOf_lt_length_iff.mpr (a.contains _)

theorem orderOf_before {U : Type} [DecidableEq U] {i j : U} {b : Axis U}
    {s t : List U} (eq : b.indices = s ++ t) (h : i ∈ s) (k : j ∉ s) :
    orderOf b i < orderOf b j := by
  rw [orderOf,orderOf,eq,List.idxOf_append_of_mem h,List.idxOf_append_of_notMem k]
  exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr h) (Nat.le_add_right ..)

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem root_iff {x : V T I R} [Fintype T] :
    x ∈ slots univ ∅ ∅ ↔ AtRoot x := by
  rcases x with t|((i|j)|(i|j)) <;> simp [AtRoot,root,slots]

namespace Schedule
variable (z : Schedule T I R)

def axis : Axis (V T I R) :=
  .sum z.terminals (.sum (.sum z.real z.reserve) (.sum z.real z.reserve))

def time : R → ℕ := orderOf z.reserve

variable [Field K] [Fintype T] [Fintype I] [Fintype R]
  {A : Mat (Axes T I) K}

def initial (A : Mat (Axes T I) K) : Board T I R K where
  matrix := initializeTable A
  rank := orderOf z.axis
  level _ := 0
  mask _ := ∅
  used := ∅
  seen := ∅
  assigned := slots univ ∅ ∅
  active := slots univ ∅ ∅
  owner := id
  parent := id

omit [Fintype T] [Fintype I] [Fintype R] [Field K] in
theorem order (i : T) (x : V T I R) (n : ¬ AtRoot x) :
    orderOf z.axis (root i) < orderOf z.axis x := by
  let a := z.terminals.indices.map (inl (β := (I ⊕ R) ⊕ (I ⊕ R)))
  have h : root i ∈ a := List.mem_map.mpr ⟨i,z.terminals.contains i,rfl⟩
  have k : x ∉ a := by
    intro m
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    exact n ⟨j,e.symm⟩
  exact orderOf_before (t := List.map inr
    (Axis.sum (Axis.sum z.real z.reserve) (Axis.sum z.real z.reserve)).indices) rfl h k

omit [Fintype I] [Fintype R] in
@[simp] theorem no_heads (A : Mat (Axes T I) K) : (z.initial A).heads = ∅ := by
  simp [Board.heads,Board.known,initial]

omit [Fintype I] [Fintype R] in
theorem canopy (alt : Alt A) : Canopy (z.initial A) 0 := by
  refine ⟨⟨alt_init alt,orderOf_inj z.axis,fun _ _ _ _ _ => le_rfl,?_,Subset.rfl,Subset.rfl,
    ?_,fun _ => ⟨mem_root.mpr (mem_univ _),rfl,rfl⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨t,rfl⟩ := root_iff.mp hi
    exact z.order t j (mt root_iff.mpr hj)
  · intro t
    ext i
    simp only [Board.mem_block,mem_singleton]
    exact ⟨fun h => h.2,by rintro rfl; exact ⟨mem_root.mpr (mem_univ _),rfl⟩⟩
  · exact fun _ hi => .inl (root_iff.mp hi)
  · simp
  · exact fun _ hi n => False.elim (n hi)
  · simp [initial]
  · simp [initial]
  · simp
  · simp
  · simp

omit [Fintype I] [Fintype R] in
theorem history (A : Mat (Axes T I) K) : History (z.initial A) [] 0 := by
  refine ⟨?_,by simp,by simp⟩
  constructor <;> simp

theorem store (alt : Alt A) : Store A (z.initial A) z.time := by
  refine ⟨same_init alt,⟨?_,?_,?_⟩,?_,?_⟩
  · exact (orderOf_inj _).injOn
  · simp [initial]
  · simp [initial]
  · exact fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩
  · simp [initial]

omit [Fintype I] [Fintype R] in
theorem safe (A : Mat (Axes T I) K) :
    Safe (z.initial A).matrix (z.initial A).used [] ((z.initial A).price [] 0) 0 := by
  have nn : ∀ x, 0 ≤ (z.initial A).price [] 0 x := by
    intro x
    simp only [Board.price,Board.base,Board.known,Board.heads,initial,cuts,charge]
    split <;> simp
  refine ⟨by simp,?_,?_,by simp [initial], fun x y _ => add_nonneg (nn x) (nn y)⟩
  · intro t; simp [Board.price,Board.base,charge,cuts,initial]
  intro k; simp [Board.price,Board.base,charge,cuts,initial,Board.known]

end Schedule
end FastLDMI.HI
