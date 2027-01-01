import FastLDMI.Labels.Indexing

/-! Principal minors on transported sets and exact preservation of feasible witnesses. -/

namespace FastLDMI.Labels
open LDMI Finset
open scoped symmDiff

variable {K : Type} {V X Y : Type*} {n x y : ℕ}

variable {U Z : Type*}

theorem twisted_mem [DecidableEq U] [DecidableEq Z] [DecidableEq V] [DecidableEq X]
    (a : U ≃ V) (b : Z ≃ X) (s : Finset U) (t : Finset Z) (d : Finset (V ⊕ X))
    (i : U ⊕ Z) :
    i ∈ s.disjSum t ∆ d.map (a.sumCongr b).symm.toEmbedding ↔
    a.sumCongr b i ∈ (s.map a.toEmbedding).disjSum (t.map b.toEmbedding) ∆ d := by
  cases i <;> simp [mem_symmDiff, mem_map_equiv]

variable [Field K]

theorem skew_iff {D : Type} (a : D ≃ V) (A : Mat V K) :
    FastLDMI.Skew (fun i j => A (a i) (a j)) ↔ Skew A :=
  a.forall_congr fun _ => a.forall_congr fun _ => Iff.rfl

/-- The row and column bijections on the selected subtypes coincide. -/
theorem principal_eq [DecidableEq U] [DecidableEq V]
    (a : U ≃ V) (A : Mat V K) (s : Finset U) (t : Finset V)
    (h : ∀ i, i ∈ s ↔ a i ∈ t) :
    (principal (fun i j => A (a i) (a j)) s).det = (principal A t).det := by
  let f : ↥s ≃ ↥t := a.subtypeEquiv h
  exact Matrix.det_submatrix_equiv_self f (principal A t)

theorem twisted_det [DecidableEq U] [DecidableEq Z] [DecidableEq V] [DecidableEq X]
    (a : U ≃ V) (b : Z ≃ X) (A : Mat (V ⊕ X) K) (s : Finset U) (t : Finset Z)
    (d : Finset (V ⊕ X)) :
    (principal (fun i j => A (a.sumCongr b i) (a.sumCongr b j))
      (s.disjSum t ∆ d.map (a.sumCongr b).symm.toEmbedding)).det =
    (principal A ((s.map a.toEmbedding).disjSum (t.map b.toEmbedding) ∆ d)).det :=
  principal_eq (a.sumCongr b) A _ _ (twisted_mem a b s t d)

/-- With any supplied equality decisions, this is the same determinant
predicate, including the two symmetric differences. -/
theorem common_det [DecidableEq V] [DecidableEq X] [DecidableEq Y]
    (J : IntegerInput V X Y K) (u : Triple V X Y) :
    Common J u ↔
      (principal J.left (u.1.disjSum u.2.1 ∆ J.tl)).det ≠ 0 ∧
      (principal J.right (u.1.disjSum u.2.2 ∆ J.tr)).det ≠ 0 := by
  change Common J u ↔ J.Feasible u
  unfold Common
  congr!

namespace Indexing

variable (e : Indexing n x y V X Y) (J : IntegerInput V X Y K)

theorem isSkew_iff : FastLDMI.IsSkew (e.encode J) ↔ IsSkew J :=
  and_congr (skew_iff e.left J.left) (skew_iff e.right J.right)

theorem common_iff (u : Witness n x y) :
    FastLDMI.Common (e.encode J) u ↔ Common J (e.witness u) := by
  classical
  have nz {a b : K} (h : a = b) : a ≠ 0 ↔ b ≠ 0 := by rw [h]
  exact and_congr
    (nz (twisted_det e.pub e.fst J.left u.1 u.2.1 J.tl))
    (nz (twisted_det e.pub e.snd J.right u.1 u.2.2 J.tr))

theorem spec_iff (s : LDMI.Result n x y) :
    FastLDMI.IntegerSpec (e.encode J) s ↔ IntegerSpec J (e.answer s) := by
  cases s with
  | none =>
    exact not_congr (e.witness.exists_congr (e.common_iff J))
  | some u =>
    refine and_congr (e.common_iff J u) (e.witness.forall_congr fun v => ?_)
    rw [e.common_iff, e.reward_eq J u, e.reward_eq J v]

end Indexing

end FastLDMI.Labels
