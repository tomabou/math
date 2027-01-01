import GeneralMatching.Progress.Second

/-! 試行成功時の不変条件と印の追加・損失・上限の統合。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

theorem Marked.grow (h : Marked F G m L t) (sub : m.V ⊆ F.I) (P : F.Fold) :
    Marked P.grow G m L t := by
  refine ⟨fun i hi => ?_,h.outside,h.room,h.sparse⟩
  rw [P.tips (sub hi)]
  exact h.cap i hi

theorem Marked.total (h : Marked F G m L t) (sub : m.V ⊆ F.R) (eq : F.leaves = G.V) :
    (∑ i ∈ m.V, t i) ≤ 2*G.V.card := by
  have bound (i : ℕ) (hi : i ∈ F.R) : t i + 1 ≤ 2*(F.tips i).card := by
    by_cases a : i ∈ m.V
    · exact h.cap _ a
    rw [h.outside _ a]
    have := card_pos.mpr (Tree.tips_present (F.roots hi))
    omega
  have amount := F.mass t bound
  rw [eq] at amount
  exact (sum_le_sum_of_subset sub).trans ((Nat.le_add_right _ _).trans amount)

def restart (k d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ := if 2*d ≤ k then 0 else t

theorem restart_eq (k d : ℕ) (m : Market) (t : ℕ → ℕ) :
    (∑ i ∈ m.V, restart k d t i) = Phase.reset k d (∑ i ∈ m.V, t i) := by
  unfold restart Phase.reset
  split <;> simp

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

variable (p : Region (nextGraph F G y b r) (F.frontier (newcomers F y b r)) (nextEdges F G c y b r) m')
  (keep : Retained m' L (offers F G N L t x b) t')
include p keep

theorem result_marks : Marked h.keep.prune G m' L t' :=
  ⟨fun _ hi => h.mark_cap p keep hi,keep.outside,keep.room,h.sparse p keep⟩

theorem step {k : ℕ} (eq : L = Phase.width G.V.card k)
    (ok : Phase.Valid G.V.card k m.deficit (∑ i ∈ m.V, t i)) (active : G.V.card < k*k) :
    Phase.Success G.V.card k m.deficit (∑ i ∈ m.V, t i) m'.deficit (∑ i ∈ m'.V, t' i) ∧
    Marked h.keep.prune G m' (Phase.width G.V.card (Phase.next k m'.deficit))
      (restart k m'.deficit t') := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at active)
  have signed := h.result_marks p keep
  have le := signed.total p.right (h.restrict h.keep).leaves
  subst L
  refine ⟨⟨h.decreasing p,le,awards F N t b,h.gained (ok.active.resolve_right hk.ne')
    (Phase.width_bounds hk ok.small).1,h.saved p keep⟩,?_⟩
  unfold Phase.next restart
  split
  · exact Marked.empty _ _ fun i hi => h.keep.prune.roots (p.right hi)
  · exact signed

end Play
end
end GM
