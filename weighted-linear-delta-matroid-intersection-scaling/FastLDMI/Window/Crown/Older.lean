import FastLDMI.Window.Crown.Mask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

/-- Moving the light siblings to the front suffices. All later tests
compare coordinates within one common family. -/
def front (l : List V) (J : Finset V) :=
  let x := OrderTape.select false J l []
  let y := OrderTape.select true J l x.val
  (⟨y.val,x.time+y.time+steps [.read,.read,.read,.read,.read,.read,.read,.write]⟩ :
    Result (List V))

theorem front_spec (l : List V) (J : Finset V) :
    (front l J).value = OrderTape.sortBy J l ∧
      (front l J).cost ≤ 14+132*l.length := by
  have x := OrderTape.select_time false J l []
  have y := OrderTape.select_time true J l (OrderTape.select false J l []).val
  refine ⟨by simp [front,OrderTape.select_val,OrderTape.sortBy],?_⟩
  simp only [front,steps,List.length_cons,List.length_nil]; omega

omit [DecidableEq V] in
theorem split_list (e : List.Sublist [i,j] (l++z)) :
    List.Sublist [i,j] l ∨ List.Sublist [i,j] z ∨ (i ∈ l ∧ j ∈ z) := by
  obtain ⟨a,b,u,r,s⟩ := List.sublist_append_iff.mp e
  cases a with
  | nil => simp only [List.nil_append] at u; exact .inr (.inl (u.symm ▸ s))
  | cons h a =>
    cases b with
    | nil => rw [List.append_nil] at u; exact .inl (u.symm ▸ r)
    | cons k b =>
      rw [List.cons_append,List.cons.injEq] at u
      refine .inr (.inr ⟨r.subset (by simp [u.1]),s.subset ?_⟩)
      have v := u.2
      cases a with
      | nil => simp only [List.nil_append] at v; rw [← v];simp
      | cons => have := congrArg List.length v; simp at this

def Later (l : List V) (i j : V) := ¬ List.Sublist [i,j] l

theorem Later.keep (u : Later l i j) (p : i ∈ J ↔ j ∈ J) :
    Later (OrderTape.sortBy J l) i j := by
  intro e
  rcases split_list e with h|h|⟨x,y⟩
  · exact u (h.trans List.filter_sublist)
  · exact u (h.trans List.filter_sublist)
  have z := p.mp (of_decide_eq_true (List.mem_filter.mp x).2)
  simp [z] at y

theorem Later.order (u : Later l i j) (p : j ∈ l) : l.idxOf j ≤ l.idxOf i := by
  by_contra! h
  have t := List.idxOf_lt_length_iff.mpr p
  have y := OrderTape.two h t
  rw [List.getElem_idxOf,List.getElem_idxOf] at y
  exact u y

theorem sorted (l : List V) (p : i ∈ H) (q : j ∈ C \ H) :
    Later (OrderTape.sortBy (C \ H) l) i j := by
  have a : i ∉ C \ H := fun z => (mem_sdiff.mp z).2 p
  intro e
  rcases split_list e with h|h|⟨x,y⟩
  · have m := h.subset (by simp : i ∈ [i,j]); simp [p] at m
  · have m := h.subset (by simp : j ∈ [i,j]); simp [(mem_sdiff.mp q).1,(mem_sdiff.mp q).2] at m
  simp [(mem_sdiff.mp q).1,(mem_sdiff.mp q).2] at y

end Crown

end
end FastLDMI.Gliding
