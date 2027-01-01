import FastLDMI.HI.FreezeGrades

/-!
# The table before removing nonsplit pairs

All positive cuts and their grade bounds are already final. The
reserve remembers which tips have sparse rows and how to order the
remaining pivots.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [Fintype T] [Fintype I] [Fintype R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}

structure Prepared (F : Frozen T I R K) (M : Mat (Axes T I) K) (d : ℕ) (stamp : R → ℕ) :
    Prop where
  same : Same M F.A F.used
  dual : Safe F.A F.used F.cuts F.p d
  bank : Reserve F.A F.used stamp
  thin : ∀ j ∈ F.used, Thin F.A j
  support : ∀ x y, Edge F.A x y → x ∈ slots univ univ F.used
  grades : Grades F d
  positive : ∀ e ∈ F.cuts, 0 < e.2
  distinct : (F.cuts.map Prod.fst).Nodup
  laminar : ∀ e ∈ F.cuts, ∀ u ∈ F.cuts, e.1 ⊆ u.1 ∨ u.1 ⊆ e.1 ∨ Disjoint e.1 u.1
  inhabited : ∀ e ∈ F.cuts, (realSet e.1).Nonempty
  growth : ∀ e ∈ F.cuts, ∀ u ∈ F.cuts, e.1 ⊂ u.1 → realSet e.1 ⊂ realSet u.1
  sealed : ∀ e ∈ F.cuts, ∀ j ∈ F.used, tip j ∈ e.1 →
    ∀ y, Edge F.A (tip j) y → y ∈ e.1 ∨ y = bud j
  span : ∀ e ∈ F.cuts, ∀ j, splits e.1 j →
    0 ≤ F.level d (tip j) ∧ F.level d (tip j) < F.atCut d e.1 ∧
    ∀ x ∈ e.1, F.level d (tip j) ≤ F.level d x ∧
      F.level d x + F.level d (tip j) ≤ 2 * F.atCut d e.1

theorem Good.prepared (h : Good z A S) (paid : Paid S) :
    Prepared S.freeze A S.round z.time := by
  refine ⟨h.table.same,?_,h.table.bank,h.table.thin,?_,h.grades paid,
    fun _ m => (prune.mem.mp m).2,?_,?_,?_,?_,?_,?_⟩
  · exact h.dual.congr (fun _ m => h.dual.proper _ (prune.mem.mp m).1)
      (prune.dist _) rfl
  · intro x y edge
    rcases x with t|((i|j)|(i|j))
    · exact mem_root.mpr (mem_univ _)
    · exact mem_fst.mpr (mem_univ _)
    · exact mem_bud.mpr (by_contra fun n => edge ((h.table.spare j n).1 y))
    · exact mem_snd.mpr (mem_univ _)
    · exact mem_tip.mpr (by_contra fun n => edge ((h.table.spare j n).2 y))
  · have sub : S.freeze.cuts.Sublist (Ledger.cuts S.log) := List.filter_sublist
    apply List.Nodup.sublist (sub.map Prod.fst)
    simpa [Ledger.cuts,Function.comp_def] using h.log_ok.distinct
  · intro e me u mu
    obtain ⟨s,a,rfl⟩ := prune.original me
    obtain ⟨t,b,rfl⟩ := prune.original mu
    exact h.log_ok.laminar _ a _ b
  · intro e me
    obtain ⟨s,a,rfl⟩ := prune.original me
    exact h.log_ok.inhabited _ a
  · intro e me u mu
    obtain ⟨s,a,rfl⟩ := prune.original me
    obtain ⟨t,b,rfl⟩ := prune.original mu
    exact h.log_ok.growth _ a _ b
  · intro e me j _
    obtain ⟨s,a,rfl⟩ := prune.original me
    exact h.log_ok.sealed _ a j
  intro e me j split
  obtain ⟨s,a,rfl⟩ := prune.original me
  have m := h.log_ok.contains h.trees a split.1
  have u := h.log_ok.span _ a j split
  rw [S.assigned m,S.atCut]
  refine ⟨by omega,u.1,fun x n => ?_⟩
  rw [S.assigned (h.log_ok.contains h.trees a n)]
  have := u.2 x n
  dsimp only
  omega

end FastLDMI.HI
