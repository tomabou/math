import Rank2.Forest.ScreenCode
import Rank2.Forest.Label

/-! Merge sort where each merge head is selected by a charged
comparison of two current registers. The split points of the initial
list depend only on its length. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace QueueOrder
open List.MergeSort.Internal

variable {A : Wire} {I K : Type}

def zipper (q : I → I → Code A Flag) : ℕ → List I → List I → Select A (List I)
  | 0, l, r => .label (l++r)
  | _+1, [], r => .label r
  | _+1, l, [] => .label l
  | d+1, i::l, j::r =>
    .branch (q i j)
      ((zipper q d l (j::r)).bind fun y => .label (i::y))
      ((zipper q d (i::l) r).bind fun y => .label (j::y))

def order (q : I → I → Code A Flag) : ℕ → List I → Select A (List I)
  | 0, l => .label l
  | _+1, [] => .label []
  | _+1, [i] => .label [i]
  | n+1, i::j::l =>
    let t := splitInTwo ⟨i::j::l,rfl⟩
    (order q n t.1.1).bind fun s =>
    (order q n t.2.1).bind fun u =>
    zipper q (i::j::l).length s u

variable [Field K] [DecidableEq K]
    {x : A K} {g : Gauge K} {w : ℕ} {q : I → I → Code A Flag}
    {c : I → I → Bool}

theorem zipped (h : ∀ i j, Meets ((q i j).run (height g) x) (c i j) w 0)
    (d : ℕ) (l r : List I) (hd : l.length+r.length ≤ d) :
    Selects g (zipper q d l r) x (fun y => y = l.merge r c) (d*(w+1)) 0 := by
  induction d generalizing l r with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [zipper,hl,List.nil_append,List.nil_merge]
    exact Selects.label rfl
  | succ d ih =>
    match l,r with
    | [],r =>
      rw [zipper,List.nil_merge]
      exact Selects.label rfl
    | i::l,[] =>
      rw [zipper,List.merge_right]
      · exact Selects.label rfl
      simp
    | i::l,j::r =>
      rw [zipper,List.merge,Nat.succ_mul,Nat.add_comm]
      rw [List.length_cons,List.length_cons] at hd
      refine Selects.branch (b:=0) (h i j) ?_
      by_cases he : c i j = true
      · rw [ite_eq_left he,ite_eq_left he]
        exact (ih l (j::r) (by rw [List.length_cons]; omega)).map fun _ ht => congrArg _ ht
      rw [ite_eq_right he,ite_eq_right he]
      exact (ih (i::l) r (by rw [List.length_cons]; omega)).map fun _ ht => congrArg _ ht

theorem ordered (h : ∀ i j, Meets ((q i j).run (height g) x) (c i j) w 0)
    (n : ℕ) (l : List I) (hn : l.length ≤ 2^n) :
    Selects g (order q n l) x (fun y => y = l.mergeSort c) (n*l.length*(w+1)) 0 := by
  induction n generalizing l with
  | zero =>
    rw [order]
    refine Selects.label ?_
    match l with
    | [] | [_] => simp
    | _::_::_ => simp at hn
  | succ n ih =>
    match l with
    | [] | [_] => rw [order]; exact Selects.label (by simp)
    | i::j::l =>
      rw [order,List.mergeSort]
      rw [pow_succ] at hn
      let t := splitInTwo ⟨i::j::l,rfl⟩
      have h₁ := t.1.2
      have h₂ := t.2.2
      have hu : t.1.1.length+t.2.1.length = (i::j::l).length := by omega
      have ha := ih t.1.1 (by omega)
      have hb := ih t.2.1 (by omega)
      refine (ha.bind (b:=0) (v:=n*t.2.1.length*(w+1)+(i::j::l).length*(w+1)) ?_).weaken ?_ le_rfl
      · rintro _ rfl
        refine hb.bind (b:=0) ?_
        rintro _ rfl
        exact zipped h _ _ _ (by rw [List.length_mergeSort,List.length_mergeSort,hu])
      rw [←Nat.add_assoc,←add_mul,←mul_add,hu]
      exact le_of_eq (by ring)

end QueueOrder
end Rank2.Forest
