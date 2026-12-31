import Rank2.Large.Defend

/-! Every retained column carries its source. A nonzero inherited
column leads to one preceding group, and a nonzero terminal column
ends the search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer Pencil

variable {m a : ℕ} {K J I U T : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {G D S : Finset (Fin m)} {C Z Z' : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {L : Matrix I (Line m) K} {p : Zones (Fin m)}
  {A : Matrix U (Line G.card) K} {i j : Fin m}
  {Y : Matrix (Line G.card) (Line G.card) K} {X : Matrix (Line G.card) T K}
  {r : T → Option (Fin m)}

def invokes (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Z : Matrix (Line m) (Line m) K)
    (A : Matrix U (Line G.card) K) :=
  ¬ Reach.Silent A (localM G C) (axis K G * supply G C R Z)

structure Sourced (p : Zones (Fin m)) (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Z : Matrix (Line m) (Line m) K)
    (X : Matrix (Line G.card) T K) (r : T → Option (Fin m)) : Prop where
  spans : X.mulVecLin.range = (axis K G * supply G C R Z).mulVecLin.range
  head : ∀ k, r k = none → X.col k ∈ (axis K G * R).mulVecLin.range
  edge : ∀ k i, r k = some i → X.col k = 0 ∨
    i ∈ p.active ∧ Disjoint G (p.group i) ∧
      X.col k ∈ (axis K G * C * proj K (p.group i) * Z).mulVecLin.range

omit [Fintype J] [Fintype T] in
theorem invokes.nonzero (hi : invokes G C R Z A)
    (ht : Reach.TestMatrix (localM G C) (axis K G * supply G C R Z) Y) :
    A*Y ≠ 0 := fun h => hi ((ht _ _).mp h)

omit [Fintype J] [Fintype T] in
theorem active_point {x : Line G.card → Fin G.card → K}
    (hs : Reach.Samples (localM G C) X Y x) (u : U) (v : Line G.card)
    (hn : (A*Y) u v ≠ 0) :
    regular (localM G C) (scales (x v)) ∧
      A * res (localM G C) (scales (x v)) * X ≠ 0 := by
  obtain ⟨hr,hx⟩ := hs v
  refine ⟨hr,fun h => hn ?_⟩
  change (A*Y).col v u = 0
  rw [Matrix.col_mul_eq_mulVec_col]
  rcases hx with he|⟨j,hj⟩
  · rw [he,Matrix.mulVec_zero]; rfl
  · rw [hj,← Matrix.col_mul_eq_mulVec_col,← Matrix.mul_assoc,h]
    rfl

omit [Fintype T] [Fintype I] in
theorem Defends.terminal (h : Defends p L C S G A) (hs : S ⊆ p.active)
    {x : Fin G.card → K} (hx : regular (localM G C) (scales x))
    {u : U} {k : T} (hn : (A * res (localM G C) (scales x) * X) u k ≠ 0)
    (hh : X.col k ∈ (axis K G * R).mulVecLin.range) : ¬ Passive L C R S := by
  refine h.done hs hx ?_
  intro he
  obtain ⟨v,hv⟩ := hh
  apply hn
  change (A * res (localM G C) (scales x) * X).col k u = 0
  rw [Matrix.col_mul_eq_mulVec_col,← hv,mulVecLin_apply,Matrix.mulVec_mulVec,he,
    Matrix.zero_mulVec]
  rfl

variable [Fintype U]
omit [Fintype J] [Fintype T] in
theorem next_failure (hc : Credit p C R Z' L (ann Z) j)
    (hj : j ∈ p.active) {u : U} {k : T} (hn : (A * X) u k ≠ 0)
    (he : X.col k ∈ (axis K G * C * proj K (p.group j) * Z).mulVecLin.range) :
    invokes (p.group j) C R Z' (A * bridge C G (p.group j)) := by
  intro hh
  let D := p.group j
  let B := A * (axis K G * C)
  have hs : Passive B C (supply D C R Z') D := by
    rw [passive_short]
    simpa only [D,B,bridge,Matrix.mul_assoc] using hh
  have hu := (rows_ann _ _).mp (hc.paid hj _ B hs)
  obtain ⟨v,hv⟩ := he
  apply hn
  change (A * X).col k u = 0
  have hw : A * (axis K G * C * proj K (p.group j) * Z) = 0 := by
    simpa only [B,Matrix.mul_assoc] using hu
  rw [Matrix.col_mul_eq_mulVec_col,← hv,mulVecLin_apply,Matrix.mulVec_mulVec,hw,
    Matrix.zero_mulVec]
  rfl

theorem Sourced.next (h : Sourced p G C R Z X r)
    {k : T} (hh : r k = some j) {u : U} (hn : (A*X) u k ≠ 0)
    (hc : ∀ j, Credit p C R Z' L (ann Z) j) :
    j ∈ p.active ∧ Disjoint G (p.group j) ∧
      invokes (p.group j) C R Z' (A * bridge C G (p.group j)) := by
  rcases h.edge k j hh with he|⟨hj,hd,he⟩
  · exact (hn (show (A*X).col k u = 0 by
      rw [Matrix.col_mul_eq_mulVec_col,he,Matrix.mulVec_zero]; rfl)).elim
  · exact ⟨hj,hd,next_failure (hc j) hj hn he⟩

omit [Fintype U] in
theorem Sourced.first (h : Sourced p G C R 0 X r) (k : T) :
    X.col k ∈ (axis K G * R).mulVecLin.range := by
  cases hh : r k with
  | none => exact h.head _ hh
  | some j =>
    rcases h.edge k j hh with he|⟨_,_,he⟩
    · rw [he]; exact zero_mem _
    · rw [Matrix.mul_zero,mulVecLin_zero,LinearMap.range_zero,Submodule.mem_bot] at he
      rw [he]; exact zero_mem _

end Rank2.Large
