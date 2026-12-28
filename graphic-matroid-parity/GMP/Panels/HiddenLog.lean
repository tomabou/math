import GMP.Panels.HiddenCover
import UMP.HIInnerDummy

/-!
# The reverse pivot order supplies all forced additions
-/

namespace GMP.Panels.Hidden

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V F : Type} [DecidableEq V] [Field F]
  {t : State V F} {U W Z : Finset V} {u v y : V} {base : V → Bool}
  {ps : List (Pivot V)} {O : Set V} {M : V → V → F}

omit [DecidableEq V] in
theorem diagonal {A : V → V → F} (rev : Pivot.Reverse A ps) :
    ∀ p ∈ ps, A p.row p.col ≠ 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl|rest
    · exact rev.1
    · exact ih rev.2.2 _ rest

theorem pivots (bi : Bipartite base t.A) (rev : Pivot.Reverse t.A ps)
    (apart : ps.Pairwise (fun p q => ∀ a b, endpoint p a ≠ endpoint q b))
    (named : ∀ p ∈ ps, (tip p,bud p) ∈ t.dummy)
    (empty : ∀ p ∈ ps, tip p ∉ U ∧ bud p ∉ U ∧ ∀ z ∈ U, ¬Adj t.A (tip p) z)
    (eq : ∀ z, z ∈ W ↔ z ∈ U ∨ ∃ p ∈ ps, z = tip p ∨ z = bud p) :
    Hidden t U W := by
  induction ps generalizing U with
  | nil =>
    obtain rfl : W = U := by ext; simp [eq]
    exact .refl
  | cons p ps ih =>
    let Y := insert (tip p) (insert (bud p) U)
    obtain ⟨tx,bx,off⟩ := empty _ List.mem_cons_self
    have edge := diagonal_edge rev.1
    have ne : tip p ≠ bud p := fun v => bi.flip edge (congrArg base v)
    have add : Hidden t U Y :=
      Hidden.refl.pair (named _ List.mem_cons_self) edge ne tx bx off
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp apart
    apply add.trans
    apply ih rev.2.2 tail (fun q mq => named q (List.mem_cons_of_mem _ mq))
    · intro q mq
      obtain ⟨a,b,c,d⟩ := cover_disjoint _ _ (sep _ mq)
      obtain ⟨x,y,f⟩ := empty _ (List.mem_cons_of_mem _ mq)
      refine ⟨by simp [Y,x,a.symm,c.symm],by simp [Y,y,b.symm,d.symm],?_⟩
      obtain ⟨nt,nb⟩ := avoids_endpoints bi rev.1 (diagonal rev.2.2 q mq) (rev.2.1 q mq)
      intro z mz
      rcases mem_insert.mp mz with rfl|m
      · exact nt
      rcases mem_insert.mp m with rfl|m
      · exact nb
      exact f _ m
    · intro z
      rw [eq]
      simp only [Y,mem_insert,List.mem_cons,or_and_right,exists_or,exists_eq_left]
      simp only [or_assoc,or_comm]

theorem of_log (log : Log O M t ps) (bi : Bipartite base t.A)
    (sub : U ⊆ W) (both : ∀ e ∈ t.dummy, e.1 ∈ W \ U ↔ e.2 ∈ W \ U)
    (only : ∀ z ∈ W \ U, OnDummy t z)
    (away : ∀ e ∈ t.dummy, e.1 ∈ W \ U → ∀ z ∈ U, ¬Adj t.A e.1 z) :
    Hidden t U W := by
  let keep (p : Pivot V) := decide (tip p ∈ W \ U)
  have named (p) (mp : p ∈ ps) : (tip p,bud p) ∈ t.dummy := by
    rw [log.stored]
    exact mem_pairs.mpr ⟨p,mp,names_pair p⟩
  apply pivots bi (log.built.reverse.filtered keep) (log.chain.separate.apart.filter _)
    (fun p m => named p (List.mem_filter.mp m).1)
  · intro p m
    obtain ⟨mp,g⟩ := List.mem_filter.mp m
    have tx : tip p ∈ W \ U := of_decide_eq_true g
    have me := named p mp
    exact ⟨(mem_sdiff.mp tx).2,(mem_sdiff.mp ((both _ me).mp tx)).2,away _ me tx⟩
  · intro z
    constructor
    · intro mz
      by_cases h : z ∈ U
      · exact .inl h
      have rest := mem_sdiff.mpr ⟨mz,h⟩
      obtain ⟨e,m,v⟩ := only _ rest
      have paired := both _ m
      rw [log.stored] at m
      obtain ⟨p,mp,eq⟩ := mem_pairs.mp m
      rw [names_pair] at eq
      subst e
      refine .inr ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true ?_⟩,v⟩
      rcases v with rfl|rfl
      · exact rest
      · exact paired.mpr rest
    · rintro (mz|⟨p,mp,v⟩)
      · exact sub mz
      obtain ⟨m,g⟩ := List.mem_filter.mp mp
      have tx : tip p ∈ W \ U := of_decide_eq_true g
      rcases v with rfl|rfl
      · exact (mem_sdiff.mp tx).1
      · exact (mem_sdiff.mp ((both _ (named _ m)).mp tx)).1

end GMP.Panels.Hidden
