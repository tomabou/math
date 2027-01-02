import NR15.Flag.OrderedAxes

/-! A fixed enumeration of the physical axes selected by a tuple. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR53.Wedge NR53.Skew NR15.Root.Flag NR15.Tier.Tree Finset Submodule Module
open scoped Classical
variable {F I N H C : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype C] [DecidableEq N] [Fintype N] {A : Wedge.Form F (N → F)}
  {d : Dual F (N → F)} {o : C → H} {stem : H → N} {v : C → N → F}
  {h : I → I} {ρ : I → ℕ} {tip : C → I} {L : I → N → F}
  {a b : Choice o} {S : Finset I}

def entries (h : I → I) (tip : C → I) : List C → List I
  | [] => []
  | i :: l => h (tip i) :: tip i :: entries h tip l

theorem mem_entries {i : I} {l : List C} :
    i ∈ entries h tip l ↔ ∃ j ∈ l, i = h (tip j) ∨ i = tip j := by
  induction l with
  | nil => simp [entries]
  | cons j l ih =>
    simp only [entries,List.mem_cons,ih]
    constructor
    · rintro (rfl|rfl|⟨k,e,t⟩)
      · exact ⟨j,Or.inl rfl,Or.inl rfl⟩
      · exact ⟨j,Or.inl rfl,Or.inr rfl⟩
      exact ⟨_,Or.inr e,t⟩
    rintro ⟨k,rfl|e,t⟩
    · exact t.imp_right Or.inl
    exact Or.inr (Or.inr ⟨k,e,t⟩)

theorem Axes.listed (c : Axes o h tip) {l : List C} (n : (l.map o).Nodup) :
    (entries h tip l).Nodup := by
  induction l with
  | nil => simp [entries]
  | cons j l ih =>
    rw [List.map_cons,List.nodup_cons] at n
    have e (i : I) (z : h i = h (tip j)) : i ∉ entries h tip l := by
      intro m
      obtain ⟨k,u,t⟩ := mem_entries.mp m
      have p : h (tip k) = h (tip j) := by
        rcases t with rfl|rfl
        · rwa [c.idem] at z
        exact z
      exact n.1 (List.mem_map.mpr ⟨k,u,(c.same _ _).mp p⟩)
    rw [entries,List.nodup_cons,List.nodup_cons]
    exact ⟨fun a => e _ (c.idem _) ((List.mem_cons.mp a).resolve_left
      (Ne.symm (c.leg _))),e _ rfl,ih n.2⟩

theorem Axes.rows (c : Axes o h tip) (a : Choice o) :
    ∃ l : List ↥(pins h tip a), l.Nodup ∧ (∀ i, i ∈ l) ∧
      l.map Subtype.val = entries h tip a.val.toList := by
  let p := entries h tip a.val.toList
  have pred (i : I) : i ∈ p ↔ i ∈ pins h tip a := by
    simp only [p,mem_entries,mem_toList,Axes.mem]
  let l : List ↥(pins h tip a) := p.attach.map (fun i => ⟨i.val,(pred _).mp i.prop⟩)
  have t : l.map Subtype.val = p := by simp [l,Function.comp_def]
  refine ⟨l,?_,?_,t⟩
  · apply List.Nodup.of_map Subtype.val
    rw [t]
    exact c.listed (choice_nodup _)
  intro i
  have m : i.val ∈ l.map Subtype.val := t.symm ▸ (pred _).mpr i.prop
  obtain ⟨j,v,q⟩ := List.mem_map.mp m
  exact (Subtype.ext q : j = i) ▸ v

end NR15.Flag.Ordered.TF
