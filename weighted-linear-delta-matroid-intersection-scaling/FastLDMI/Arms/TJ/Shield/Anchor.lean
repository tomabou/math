import FastLDMI.Arms.TJ.Shield.Flat

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

theorem exposed_away (e : exposed D m A i) : i ∉ erased D m A.zone := by
  intro h
  exact e.2.2.1 (mem_filter.mp h).2.2

theorem exposed_start (u : F.Rule h B A) (e : exposed D m A i) :
    ∃ p, F.starts (Star.unitVec K i) p := by
  apply Book.exists_first
  intro h
  have z := (u.iff _).mp h i e.1
  simp [e.2.2.2] at z

theorem tested_mem (v : KernelTest B s f (Star.unitVec K i)) : i ∈ s := by
  by_contra t
  apply (one_ne_zero : (1:K) ≠ 0)
  exact (v 0 0 1 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun j h => by simp [show j ≠ i from fun e => t (e ▸ h)])).2.2

theorem anchor (p : F.Rule h B A) (q : Sparse h B A.zone D m)
    (n : exposed D m A i) (y : F.starts (Star.unitVec K i) e)
    (w : F.starts r e) : r i ≠ 0 := by
  have d := tested_mem (p.first _ _ y).1.2
  intro g
  have v : Supp (F.pick e) (Star.unitVec K i) := by
    intro j b
    simp [show j ≠ i from fun z => b (z.symm ▸ d)]
  have k (j) (l : j ∈ F.pick e) : B i j = 0 := by
    by_contra l'
    have f := q.row i n.1 n.2.1 j ((p.pick e).sub l) l'
    exact n.2.2.1 (f ▸ (p.pick e).sub l)
  have z := ((p.first _ _ w).1.2 (Star.unitVec K i) 0 0 v
    ((Star.dot_unit ..).trans n.2.2.2) ((Star.dot_unit ..).trans g) (fun j l => by
      rw [Matrix.mulVec,Star.dot_unit,p.clean.alt.skew,k _ l]
      simp)).1
  simpa using congrFun z i

theorem anchor_test (p : F.Rule h B A) (q : Sparse h B A.zone D m)
    (n : exposed D m A i) (y : F.starts (Star.unitVec K i) e)
    (w : F.before r e) : r i = 0 ↔ r ⬝ᵥ F.arm e = 0 := by
  refine ⟨fun a => Classical.byContradiction fun v => anchor p q n y ⟨w,v⟩ a,?_⟩
  intro z
  by_contra b
  have u := anchor p q n y (Book.starts_add y w z (-(r i)⁻¹))
  exact u (by simp [inv_mul_cancel₀ b])

theorem anchor_unique (p : F.Rule h B A) (q : Sparse h B A.zone D m)
    (n : exposed D m A i) (y : F.starts (Star.unitVec K i) e)
    (w : F.starts (Star.unitVec K j) e) : i = j := by
  by_contra z
  exact anchor p q n y w (by simp [z])

end Shield

end
end FastLDMI.Arms.TJ
