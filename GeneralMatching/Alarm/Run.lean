import GeneralMatching.Alarm.Inspect

/-! 走査リストに残っていない各辺が既に処理済み、という不変条件。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}
variable {file : Files} {A : Reals} {z' : Pool} {env : Engine}

namespace EngineOK
variable (p : EngineOK n F G K s y τ a g r file t tags h A)
include p

theorem enter (he : e ∈ G.E) (pending : Pending n F G s y τ a g t z' (e::l))
    (w : G.joins v e u) (left : seen F s v) (right : ¬ seen F s u) :
    Pending n F G s y τ a g t
      (bid (setup n file t tags h A) z' (source F s u) (gap G a e,e)) l := by
  obtain ⟨f,c,rest⟩ := pending
  have hu := (ends p.design he w).2
  refine ⟨_,⟨c.sync.revise p.stamp p.sm hu _,c.present.one he w left,
    p.toPrepared.update c.sync c.booked hu _⟩,?_⟩
  intro i hi no
  by_cases eq : i = e
  · subst i; exact single w left right
  exact (rest _ hi (by simp [eq,no])).one _ _

theorem pair (he : e ∈ G.E) (pending : Pending n F G s y τ a g t z' (e::l))
    (left : seen F s (G.a e)) (right : seen F s (G.b e)) :
    Pending n F G s y τ a g t (lock n z' e (gap G a e)) l := by
  obtain ⟨f,c,rest⟩ := pending
  refine ⟨f,⟨c.sync,c.present.meet he (p.small _ he) left right,c.booked⟩,?_⟩
  intro i hi no
  by_cases eq : i = e
  · subst i; exact both left right
  exact (rest _ hi (by simp [eq,no])).meet (p.small _ hi) (p.small _ he)

theorem insert (he : e ∈ G.E) (pending : Pending n F G s y τ a g t z' (e::l)) :
    Pending n F G s y τ a g t (insertEdge (setup n file t tags h A) z' e) l := by
  rw [insertEdge,p.inspect he]
  simp only [register,source,decide_eq_true_eq]
  by_cases x : seen F s (G.a e)
  · rw [if_pos x]
    by_cases w : seen F s (G.b e)
    · rw [if_pos w]; exact p.pair he pending x w
    rw [if_neg w]
    exact p.enter he pending (.inl ⟨rfl,rfl⟩) x w
  rw [if_neg x]
  by_cases w : seen F s (G.b e)
  · rw [if_pos w]; exact p.enter he pending (.inr ⟨rfl,rfl⟩) w x
  rw [if_neg w]
  obtain ⟨f,c,rest⟩ := pending
  refine ⟨f,c,fun i hi no => ?_⟩
  by_cases eq : i = e
  · subst i; exact neither x w
  exact rest i hi (by simp [eq,no])

theorem process (ok : OnEdges G.E l) (pending : Pending n F G s y τ a g t z' l) :
    let w := Alarm.process (setup n file t tags h A) z' l
    (∃ f, Served n F G s y τ a g t w f ∧ Covered n F G s a f w.2.1) ∧
    volume n w.2.1 ≤ volume n z'.2.1 + l.length := by
  induction l generalizing z' with
  | nil =>
    obtain ⟨f,c,t⟩ := pending
    exact ⟨⟨f,c,fun _ h => t _ h (List.not_mem_nil)⟩,le_rfl⟩
  | cons e l ih =>
    have he := ok _ List.mem_cons_self
    have m := ih (fun i hi => ok _ (List.mem_cons_of_mem _ hi)) (p.insert he pending)
    refine ⟨m.1,m.2.trans ?_⟩
    have le : volume n (insertEdge (setup n file t tags h A) z' e).2.1 ≤
        volume n z'.2.1 + 1 := by
      rw [insertEdge,register]
      split
      · split
        · exact volume_put (p.small _ he)
        exact Nat.le_succ _
      split <;> exact Nat.le_succ _
    rw [List.length_cons]; omega

end EngineOK
end
end GM.Alarm

