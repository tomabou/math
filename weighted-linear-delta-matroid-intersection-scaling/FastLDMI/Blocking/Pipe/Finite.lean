import FastLDMI.Blocking.Pipe.Tree

/-! Finiteness is independent of the validity of provisional
failures. Both internal calls move to a strictly earlier contact. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}


theorem Search.bounds (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    t₀.visited ⊆ H ∧ ∀ k, Shorter H B b₀ k → Arms.Dag.Top t₀.visited k := by
  induction p with
  | done => exact ⟨empty_subset _,fun _ _ _ t => (notMem_empty _ t).elim⟩
  | @fork b k t₁ t₂ V W z p q ih jh =>
    have s : Splice b B H k := test_some z
    have c := a.open g s
    obtain ⟨l,m⟩ := ih c
    have f := m k (a.open_short g s)
    have v := a.close g s f (l.trans g.later) p.report (p.full c)
    obtain ⟨r,n⟩ := jh v
    have t := n k (a.close_short g s p.includes)
    refine ⟨insert_subset s.last.1 (union_subset l r),?_⟩
    intro i u j w
    have y := u.lt s
    rcases mem_insert.mp w with rfl|v
    · exact y
    exact ((mem_union.mp v).elim (f j) (t j)).trans y

theorem Search.top (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀)
    (v : Shorter H B b₀ i) : Arms.Dag.Top t₀.visited i :=
  (p.bounds g a).2 _ v

theorem Search.valid_second (g : Scheme T H φ B)
    (a : Valid T H φ b₀) (s : Splice b₀ B H k)
    (p : Search o T H φ B (first T φ B b₀ k) t₁ U) :
    Valid T H φ (second B b₀ k U) := by
  have t := a.open g s
  exact a.close g s (p.top g t (a.open_short g s))
    ((p.bounds g t).1.trans g.later) p.report (p.full t)

theorem search (o : Arms.Dag.Order I) (g : Scheme T H φ B)
    (a : Valid T H φ b₀) : ∃ t U, Search o T H φ B b₀ t U := by
  have step (k : I) (b₀ : Lane I K) (a : Valid T H φ b₀)
      (z : probe o H b₀.screen (B b₀.j) = some k) :
      ∃ t U, Search o T H φ B b₀ t U := by
    generalize e : (H.filter (· < k)).card = n
    induction n using Nat.strong_induction_on generalizing k b₀ with
    | h n ih =>
      have s : Splice b₀ B H k := test_some z
      have sub (b) (f : Valid T H φ b) (u : Shorter H B b k) :
          ∃ t U, Search o T H φ B b t U := by
        cases q : probe o H b.screen (B b.j) with
        | none => exact ⟨_,_,.done q⟩
        | some i =>
          have r := test_some q
          have p := u.lt r
          have y : H.filter (· < i) ⊂ H.filter (· < k) := by
            refine ⟨fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans p⟩,?_⟩
            exact fun w => (lt_irrefl i)
              (mem_filter.mp (w (mem_filter.mpr ⟨r.last.1,p⟩))).2
          exact ih _ ((card_lt_card y).trans_eq e) i b f q rfl
      obtain ⟨t,U,x⟩ := sub _ (a.open g s) (a.open_short g s)
      obtain ⟨l,V,y⟩ := sub _ (x.valid_second g a s) (a.close_short g s x.includes)
      exact ⟨_,_,.fork z x y⟩
  cases z : probe o H b₀.screen (B b₀.j) with
  | none => exact ⟨_,_,.done z⟩
  | some k => exact step k b₀ a z

end Lane
end
end FastLDMI.Blocking.Route.Pipe
