import FastLDMI.Unroll.Path

/-! # Stable partition keeps all completed branches contiguous -/
open LDMI Finset
namespace FastLDMI.OrderTape
variable {V : Type} [DecidableEq V] {l r : List V} {x y z : V} {C D : Finset V}

def Interval (l : List V) (C : Finset V) :=
  ∀ x y z, List.Sublist [x,y,z] l → x ∈ C → z ∈ C → y ∈ C

def sortBy (C : Finset V) (l : List V) :=
  let tag := fun x => decide (x ∈ C)
  l.filter tag ++ l.filter (fun x => !(tag x))

theorem permutation (l : List V) (C : Finset V) : (sortBy C l).Perm l :=
  List.filter_append_perm _ _

omit [DecidableEq V] in
theorem separate (h : List.Sublist [x,y,z] (l ++ r)) :
    List.Sublist [x,y,z] l ∨ List.Sublist [x,y,z] r ∨ (x ∈ l ∧ z ∈ r) := by
  obtain ⟨a,b,e,u,v⟩ := List.sublist_append_iff.mp h
  match a with
  | [] => simp only [List.nil_append] at e; exact .inr (.inl (e.symm ▸ v))
  | i::t =>
    match b with
    | [] => rw [List.append_nil] at e; exact .inl (e.symm ▸ u)
    | j::b =>
      rw [List.cons_append,List.cons.injEq] at e
      refine .inr (.inr ⟨u.subset (by simp [e.1]),v.subset ?_⟩)
      have k := e.2
      match t with
      | [] => rw [← show [y,z] = j::b from k]; simp
      | c::[] =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at k
        simp [k.2.1]
      | c::d::t =>
        have := congrArg List.length k
        simp at this

theorem sorted (C : Finset V) (l : List V) : Interval (sortBy C l) C := by
  intro i j k e _ h
  rcases separate e with w | w | ⟨_,w⟩
  · exact of_decide_eq_true (List.mem_filter.mp (w.subset (by simp : j ∈ [i,j,k]))).2
  · have m := w.subset (by simp : k ∈ [i,j,k])
    simp [h] at m
  simp [h] at w

theorem retain (v : Interval l C) (w : ∀ i j, i ∈ C → j ∈ C → (i ∈ D ↔ j ∈ D)) :
    Interval (sortBy D l) C := by
  intro i j k e a b
  rcases separate e with h | h | ⟨u,t⟩
  · exact v i _ k (h.trans List.filter_sublist) a b
  · exact v i _ k (h.trans List.filter_sublist) a b
  have g := (w _ _ a b).mp (of_decide_eq_true (List.mem_filter.mp u).2)
  simp [g] at t

end FastLDMI.OrderTape
