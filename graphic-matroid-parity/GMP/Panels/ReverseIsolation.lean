import GMP.Panels.TwoNames

/-!
# Acyclicity of tip-to-bud contacts

The chronological log forbids a nonempty family of dummy pairs in
which every tip meets a different bud in the family.
-/

namespace GMP.Panels

open GMP.Graphic UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} {t : State V Bit} {ps : List (Pivot V)} {O : Set V} {M : V → V → Bit}
  {base : V → Bool} {e : V × V}

theorem no_pivot_cycle (bi : Bipartite base t.A) (rev : Pivot.Reverse t.A ps)
    (P : Pivot V → Prop)
    (next : ∀ p ∈ ps, P p → ∃ q ∈ ps, P q ∧ bud q ≠ bud p ∧ Adj t.A (tip p) (bud q)) :
    ∀ p ∈ ps, ¬ P p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail : ∀ q ∈ ps, ¬ P q := by
      apply ih rev.2.2
      intro q mq picked
      obtain ⟨r,mr,hit⟩ := next q (List.mem_cons_of_mem _ mq) picked
      rcases List.mem_cons.mp mr with rfl | m
      · exact ((avoids_endpoints bi rev.1 (Hidden.diagonal rev.2.2 q mq)
          (rev.2.1 q mq)).2 hit.2.2).elim
      exact ⟨r,m,hit⟩
    intro q mq
    rcases List.mem_cons.mp mq with rfl | m
    · intro picked
      obtain ⟨r,mr,a,ne,_⟩ := next _ List.mem_cons_self picked
      rcases List.mem_cons.mp mr with rfl | m
      · exact ne rfl
      exact tail _ m a
    · exact tail _ m

theorem no_dummy_cycle [DecidableEq V] (bi : Bipartite base t.A) (log : Log O M t ps)
    (P : V × V → Prop)
    (next : ∀ e ∈ t.dummy, P e → ∃ f ∈ t.dummy, P f ∧ f.2 ≠ e.2 ∧ Adj t.A e.1 f.2)
    (me : e ∈ t.dummy) : ¬ P e := by
  rw [log.stored] at next me
  obtain ⟨p,mp,eq⟩ := mem_pairs.mp me
  rw [names_pair] at eq
  subst e
  refine no_pivot_cycle bi log.built.reverse (fun p => P (tip p,bud p)) ?_ _ mp
  intro q mq picked
  obtain ⟨f,mf,hit⟩ := next _ (mem_pairs.mpr ⟨q,mq,names_pair q⟩) picked
  obtain ⟨r,mr,eq⟩ := mem_pairs.mp mf
  rw [names_pair] at eq
  subst f
  exact ⟨r,mr,hit⟩

end GMP.Panels
