import GMP.Time.Search.MiniFresh
import GMP.Time.Search.MiniExtend

/-!
# No binary search is needed at a fresh high position
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local.Turn

structure Single (b : System) : Prop where
  ranked : b.Ranked
  one : ∀ {i j x y}, b.edges i j → b.edges x y → i = x
  new : ∀ {i j}, b.edges i j → b.day ≤ b.date i j

variable {s t : State} {b : System} {l : List Signal} {x y : ℕ}

theorem first_minimal (g : b.Ranked) (p : first b s x y) (d : b.date x y = b.day) :
    b.minimal (unseen b s.scan) x y :=
  ⟨⟨p.1.1,d⟩,fun _ a _ v e =>
    (g.minimal (R:=waiting b s) (fun _ _ h => h.1) p).2 _ a _ v e.1⟩

theorem Single.finished (g : Single b) (h : done b s)
    (a : x < b.k) (d : y < b.k) (p : b.edges x y) (u : b.date x y = b.day) :
    s.scan x y := by
  by_contra r
  have w : waiting b s x y := ⟨p,r⟩
  rcases h with none|⟨i,_,j,_,q,m⟩
  · exact none ⟨_,a,_,d,w⟩
  have eq := g.one q.1.1.1 p
  subst i
  have le : b.index j ≤ b.index y :=
    le_of_not_gt (fun lt => q.1.2 _ d w ((System.lowOrder p q.1.1.1).mpr lt))
  have ready : b.date x j ≤ b.date x y :=
    Nat.add_le_add_left (g.ranked.lower q.1.1.1 p le) _
  exact m (le_antisymm (ready.trans u.le) (g.new q.1.1.1))

theorem History.output (h : History b s l t) (g : Single b) (e : Equivalence s.scan) :
    Output b s.scan l t.scan := by
  induction h with
  | halt stop => exact .stop e (fun _ a _ d p q => g.finished stop a d p q)
  | next head _ ih =>
    cases head with
    | @merge x y a d f p =>
      exact (ih (joinR.equiv e x y)).prepend e a d (first_minimal g.ranked f p)

theorem History.work (h : History b s l t) (e : Equivalence s.work) :
    Equivalence t.work ∧ Included s.work t.work ∧ Included (Offered b l) t.work ∧
      Spans b s.work l t.work := by
  induction h with
  | halt =>
    exact ⟨e,.refl _,by simp [Included,Offered],fun _ _ f _ => f⟩
  | @next u _ _ _ ks head _ ih =>
    cases head with
    | @merge x y _ _ _ _ =>
      obtain ⟨g,m,n,q⟩ := ih (joinR.equiv e x y)
      refine ⟨g,fun _ _ p => m _ _ (.inl p),?_,?_⟩
      · intro i j p
        rcases List.mem_cons.mp p with eq|z
        · have ids : i = x ∧ j = y := by simpa using eq
          rw [ids.1,ids.2]
          exact m _ _ (.inr (.inl ⟨e.refl _,e.refl _⟩))
        exact n _ _ z
      intro B E v f
      exact q _ E (joinR.inside u.work x y E v (f _ _ List.mem_cons_self))
        (fun _ _ p => f _ _ (List.mem_cons_of_mem _ p))

theorem History.all (h : History b s l t) : ∀ p ∈ l, p.1 = true := by
  induction h with
  | halt => simp
  | next head _ ih =>
    cases head
    intro p z
    rcases List.mem_cons.mp z with rfl|q
    · rfl
    exact ih _ q

end Local.Turn

end GMP.Search.Mini

