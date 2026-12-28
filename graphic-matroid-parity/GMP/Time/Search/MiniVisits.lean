import GMP.Time.Search.MiniTouchRun

/-!
# First writes without revisiting a target
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Touch

structure Result (k : ℕ) (R A : Pred) (l : List ℕ) (B : Pred) : Prop where
  nodup : l.Nodup
  hits : ∀ j, j ∈ l ↔ j < k ∧ R j ∧ A j
  left : ∀ j, B j ↔ A j ∧ j ∉ l

theorem History.result {k : ℕ} {R A B : Pred} {l : List ℕ}
    (h : History k R A l B) : Result k R A l B := by
  induction h with
  | halt f =>
    refine ⟨.nil,fun j => ?_,by simp⟩
    exact ⟨by simp,fun g => (f _ g.1 g.2.1 g.2.2).elim⟩
  | @next u v w i l head _ ih =>
    cases head with
    | hit hi r a =>
      refine ⟨.cons (fun m => ((ih.hits i).mp m).2.2.2 rfl) ih.nodup,?_,?_⟩
      · intro j
        rw [List.mem_cons,ih.hits]
        by_cases e : j = i
        · subst j
          exact ⟨fun _ => ⟨hi,r,a⟩,fun _ => .inl rfl⟩
        exact ⟨fun p => let q := p.resolve_left e; ⟨q.1,q.2.1,q.2.2.1⟩,
          fun q => .inr ⟨q.1,q.2.1,q.2.2,e⟩⟩
      intro j
      rw [ih.left,List.mem_cons]
      simp only [remove,not_or,and_assoc]

theorem Result.bound {k : ℕ} {R A B : Pred} {l : List ℕ}
    (p : Result k R A l B) : l.length ≤ k := by
  rw [← List.toFinset_card_of_nodup p.nodup,← Finset.card_range k]
  apply Finset.card_le_card
  intro j h
  exact Finset.mem_range.mpr ((p.hits j).mp (List.mem_toFinset.mp h)).1

end Touch

end GMP.Search.Mini

