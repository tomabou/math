import GMP.Panels.Schedule.JournalClosed

namespace GMP.Panels.Commit.Journal

open GMP.Shell Finset

variable {n i j : ℕ} {b : Book} {o : Owners n} {order : Order n} {w : Policy}
  {x y : Fin n} {xs : List (Fin n)} {a c : Ledger}


theorem Clear.exits (u : Clear b a xs) (w : Policy) (o : Owners n)
    (order : Order n) (y : Fin n) :
    y ∈ exclusions b w o order a xs ↔
      (∃ x ∈ xs, y ∈ orbit b x (order x)) ∨
      ∃ i, (terminal a i).2.2 = false ∧
        (terminal (logs b w a xs) i).2.2 = true ∧ y ∈ covers o i := by
  induction xs generalizing a with
  | nil =>
    simp only [exclusions,logs]
    simp
    intro _ left right
    rw [left] at right
    contradiction
  | cons x xs ih =>
    rw [exclusions,logs,mem_union,adopted,mem_union,release_iff u,ih (u.tail w)]
    constructor
    · rintro ((one|⟨i,off,on,mem⟩)|rest|⟨i,off,on,mem⟩)
      · exact .inl ⟨_,List.mem_cons_self,one⟩
      · exact .inr ⟨i,off,((u.tail w).closed _ _).mpr (.inl on),mem⟩
      · obtain ⟨x',mx',entry⟩ := rest
        exact .inl ⟨x',List.mem_cons_of_mem _ mx',entry⟩
      · refine .inr ⟨i,?_,on,mem⟩
        apply Bool.eq_false_iff.mpr
        intro was
        have now := (close u w i).mpr (.inl was)
        rw [off] at now
        contradiction
    rintro (⟨z,mz,mem⟩|⟨i,off,on,mem⟩)
    · rcases List.mem_cons.mp mz with rfl|mz
      · exact .inl (.inl mem)
      exact .inr (.inl ⟨_,mz,mem⟩)
    cases e : (terminal (record a w (b.info x.val) x.val) i).2.2 with
    | false => exact .inr (.inr ⟨_,e,on,mem⟩)
    | true => exact .inl (.inr ⟨_,off,e,mem⟩)

end GMP.Panels.Commit.Journal
