import FastLDMI.Window.Charge.Fetch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

/-! # At most one heavy arm in the answer -/

theorem probe_unique (D E : Data V K) (z : Trace V) (f : V → K) (i : V)
    (e : ∀ j ∈ w, D.hub j = h) : Exclusive (showTest D E z f i) w.toFinset := by
  intro t s a i u x j v y
  unfold showTest at a
  dsimp only at a
  rw [pack_probes,packed] at a
  exact (distinct_iff.mp a.1).1 x y
    ((e i (List.mem_toFinset.mp u)).trans (e j (List.mem_toFinset.mp v)).symm)

theorem single {A : LDMI.Mat (Axes Bool V) K} {d w l : Finset V}
    (e : Exclusive A w) (m : d ⊆ w ∪ l) (p : Complete A d) : d.card ≤ l.card+1 := by
  have k : (d ∩ w).card ≤ 1 := by
    apply card_le_one.mpr
    intro i n j a
    exact e _ _ p _ (mem_inter.mp n).2 (mem_inter.mp n).1 _ (mem_inter.mp a).2 (mem_inter.mp a).1
  have b : d ⊆ l ∪ (d ∩ w) := by
    intro i n
    exact mem_union.mpr (or_iff_not_imp_left.mpr
      fun t => mem_inter.mpr ⟨n,(mem_union.mp (m n)).resolve_right t⟩)
  exact (card_le_card b).trans ((card_union_le ..).trans (Nat.add_le_add_left k _))

theorem decode_win {A : LDMI.Mat (Axes Bool V) K} {o : Option (Win Bool V)}
    (e : Exclusive A w.toFinset)
    (c : Correct A univ (w.toFinset ∪ l.toFinset) o)
    (k : ∃ d, d ⊆ w.toFinset ∪ l.toFinset ∧ Complete A d) :
    ∃ r, o = some r ∧ r.pairs.Nodup ∧ r.pairs.toFinset ⊆ w.toFinset ∪ l.toFinset ∧
      Complete A r.pairs.toFinset ∧ r.pairs.length ≤ l.length+1 := by
  cases o with
  | none =>
    obtain ⟨d,b,p⟩ := k
    exact (c univ d ⟨subset_univ _,b,by simp,p⟩).elim
  | some r =>
    obtain ⟨⟨_,m,a,p⟩,n,_⟩ := c
    have b : r.terms.toFinset = univ := eq_univ_of_card r.terms.toFinset (by simpa)
    rw [b] at p
    exact ⟨r,rfl,n,m,p,by
      rw [← List.toFinset_card_of_nodup n]
      exact (single e m p).trans (Nat.add_le_add_right (List.toFinset_card_le ..) _)⟩

end
end FastLDMI.Gliding
