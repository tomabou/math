import GMP.Time.Search.Moment

/-!
# A completed prefix leaves no undated outer wall

In contrast to a hit inside round j, a miss after k complete rounds
has every timestamp strictly below k. The stronger fact follows by
strengthening exactly the invariant at round boundaries.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input

variable {V : Type} [DecidableEq V] [Fintype V] {t : State V Bit}
  {P : State V Bit → Prop} {c : Config V} {M : V → V → Bit} {k : ℕ}

def Past (t : State V Bit) (k : ℕ) := ∀ H ∈ t.cuts, t.tick H < k

theorem completed (a : c.SearchTree P) (init : P (c.start M))
    (supp : ∀ x y, Adj M x y → x ∈ c.roots ∨ x ∈ c.input)
    (done : c.before M k = .done t) : Past t k := by
  let Q (j : ℕ) (u : State V Bit) := c.Facts j u ∧ (c.view u).Timed j
  let I (j : ℕ) (u : State V Bit) := c.model.Ready P j u ∧ Q j u ∧ Past u j
  have base : I 0 (c.start M) := by
    refine ⟨Model.initial init (a.fit init),
      ⟨⟨Config.input_start supp,Config.age_start _,.start _ _,.start _ _⟩,
        Model.Frame.Timed.empty rfl⟩,?_⟩
    simp [Past,Config.start]
  have safe (i) : c.model.Preserve P i (Q i) := by
    intro u v step old
    obtain ⟨facts,move⟩ := a.transition step old.1
    exact ⟨facts,move.timed old.2⟩
  have checked : Ensures (I k) (c.model.Hit P) (c.before M k) := by
    have law := a.inv.paths.updates.law
    refine sweep_spec (f := c.model.round) I k (c.start M) base ?_
    intro i _ u hu
    apply ((safe i).lower law hu.1 hu.2.1).next
    intro v hv
    exact ((safe i).upper law hv.1 hv.2).map fun r hr =>
      ⟨hr.1,⟨hr.2.1.next,hr.2.2.later⟩,fun _ m => Nat.lt_succ_of_le (hr.2.2.bound _ m)⟩
  rw [done] at checked
  exact checked.2.2

variable {n m : ℕ} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Family (Node n m)}

theorem Sound.missed (a : Sound f t) (hs : UMP.Independent A s)
    (done : (Reverse.execute A s (2*m+n) k).1 = .done t) :
    Dated f (config A s) t k ∧ Past t k := by
  obtain ⟨P,tree,ids,init⟩ := Reverse.input_tracking hs (Nat.le_add_right _ _)
  obtain ⟨h,_⟩ := UMP.Certified.table_spec hs
  have eq := (Reverse.metered_input hs (Nat.le_add_right _ n) k).1.symm.trans done
  rw [Reverse.chartAt_eq h] at init eq
  have supp := Reverse.support_padded (N := 2*m+n) h
  obtain ⟨ready,facts,audit⟩ := tree.stop init supp eq
  have marks := tree.stamped ids init supp eq
  refine ⟨⟨a,audit.clock.clock _,facts.blocks.covered,?_,marks.split⟩,completed tree init supp eq⟩
  intro e he u hu same
  by_contra diff
  exact (ids.unique t ready.good e he).2 u hu (Ne.symm diff) |>.2 <| same.symm

theorem Dated.maximal_positive {i : ℕ} (h : Dated f (config A s) t k)
    (past : Past t k) (hi : i < f.size) (top : f.parent (.wall i) = none) : f.keep k i := by
  refine ⟨hi,?_⟩
  rw [limit,top,(h.records i hi).1]
  exact past _ (h.member hi)

end GMP.Search.Cuts.Family
