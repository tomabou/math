import FastLDMI.Blocking.Pipe.Series.PeriodSpec

/-! Maxima from a list of candidates, allowing repetitions and dominated omissions. Only listed addresses are touched. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

/-- A short list is sufficient when it dominates the entire filter. -/
def Dominates (Z : Finset X) (l : List X) :=
  ∀ a ∈ Z, ∃ b ∈ l, b ∈ Z ∧ a ≤ b

def consider (Z : Finset X) (a : X) (j : Option X) : Option X :=
  if a ∈ Z then
    match j with
    | none => some a
    | some x => if x < a then some a else j
  else j

def selectTop (Z : Finset X) : List X → Option X
  | [] => none
  | a::l => consider Z a (selectTop Z l)

theorem selectTop_max (Z : Finset X) (l : List X) :
    Arms.Dag.Order.Maximal (l.toFinset ∩ Z) (selectTop Z l) := by
  induction l with
  | nil => simp [selectTop,Arms.Dag.Order.Maximal]
  | cons a l ih =>
    rw [selectTop]; unfold consider
    cases h : selectTop Z l with
    | none =>
      rw [h] at ih
      change l.toFinset ∩ Z = ∅ at ih
      rw [List.toFinset_cons]
      by_cases y : a ∈ Z
      · rw [if_pos y,insert_inter_of_mem y,ih]
        simp [Arms.Dag.Order.Maximal]
      rw [if_neg y,insert_inter_of_notMem y,ih];rfl
    | some x =>
      rw [h] at ih
      change x ∈ l.toFinset ∩ Z ∧ _ at ih
      rw [List.toFinset_cons]
      by_cases y : a ∈ Z
      · rw [if_pos y,insert_inter_of_mem y]
        dsimp only
        by_cases z : x < a
        · rw [if_pos z]
          refine ⟨mem_insert_self ..,fun i v => ?_⟩
          rcases mem_insert.mp v with rfl|k
          · exact le_rfl
          exact (ih.2 _ k).trans z.le
        rw [if_neg z]
        refine ⟨mem_insert_of_mem ih.1,fun i v => ?_⟩
        rcases mem_insert.mp v with rfl|k
        · exact le_of_not_gt z
        exact ih.2 _ k
      rw [if_neg y,insert_inter_of_notMem y]
      exact ih

theorem selectTop_eq (d : Arms.Dag.Order X) (l : List X) (h : Dominates Z l) :
    selectTop Z l = d.peak Z := by
  have u := selectTop_max Z l
  have v := d.peak_max Z
  cases e : selectTop Z l <;> cases f : d.peak Z <;> rw [e] at u <;> rw [f] at v
  · obtain ⟨x,m,n,_⟩ := h _ v.1
    exact (notMem_empty _ (show x ∈ (∅ : Finset X) by
      rw [←show l.toFinset ∩ Z = ∅ from u]
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr m,n⟩)).elim
  · have z := (mem_inter.mp u.1).2
    rw [show Z = ∅ from v] at z
    exact (notMem_empty _ z).elim
  · obtain ⟨_,m,n,w⟩ := h _ v.1
    exact congrArg some (le_antisymm (v.2 _ (mem_inter.mp u.1).2)
      (w.trans (u.2 _ (mem_inter.mpr ⟨List.mem_toFinset.mpr m,n⟩))))

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

