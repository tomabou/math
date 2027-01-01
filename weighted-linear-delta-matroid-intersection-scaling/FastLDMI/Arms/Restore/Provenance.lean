import FastLDMI.Arms.Restore.Partition

/-! # All per-block correction conditions from physical regularity -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}


noncomputable def direction (B : Matrix V V K) (D : Finset V)
    (A : I → Site V K) (M : Finset I) (i : I) :=
  if i ∈ M then wire B (A i) (selected D (A i)) else 0


namespace Cut
variable (p : Cut h B S D F U A T M)
include p

theorem clear_of (w : Supp D x)
    (b : ∀ l, conditions D F A M l ⬝ᵥ x = 0) : Clear B (heads B D U A M) x := by
  intro v y
  have t : Away F x := by
    intro i m
    simpa [conditions] using b (.inl ⟨i,m⟩)
  rw [dotProduct_comm,← p.parts w t,add_dotProduct,sum_dotProduct,
    zero_dot (piece_supp U x) (p.tail v y),zero_add]
  apply sum_eq_zero
  intro i m
  rcases p.source (p.via m) v y with l|⟨_,e⟩
  · rw [dotProduct_comm]
    refine l.silent ⟨(piece_supp _ _).mono inter_subset_left,?_⟩
    rw [← piece_swap];exact b (.inr ⟨i,m⟩)
  rw [e]
  exact zero_dot (piece_supp _ _) (p.line m).1.2

theorem clear_iff (w : Supp D x) :
    Clear B (heads B D U A M) x ↔ ∀ l, conditions D F A M l ⬝ᵥ x = 0 := by
  refine ⟨fun b => ?_,p.clear_of w⟩
  exact p.independent.reflect p.clean.alt p.regular _ (by simp [p.count])
    (fun z y k i => p.clear_of y k _ ⟨i,rfl⟩) w (fun i => b _ ⟨i,rfl⟩)

theorem separate (m : i ∈ T) (w : Supp D x) (k : Clear B (heads B D U A M) x) :
    ∃ u, Supp (selected D (A i)) u ∧ (A i).normal ⬝ᵥ u = 0 ∧ (A i).off (B *ᵥ (x-u)) := by
  have b := (p.clear_iff w).mp k
  have t : Away F x := by
    intro i m
    simpa [conditions] using b (.inl ⟨i,m⟩)
  have y (j) (n : j ∈ M) : (A j).inside (piece (selected D (A j)) x) := by
    refine ⟨(piece_supp _ _).mono inter_subset_left,?_⟩
    rw [← piece_swap]; exact b (.inr ⟨j,n⟩)
  have g (j) (n : j ∈ M) (a : j ≠ i) : (A i).off (B *ᵥ piece (selected D (A j)) x) :=
    p.orth _ (p.via n) _ m a _ (y _ n)
  by_cases u : i ∈ M
  · refine ⟨_,piece_supp _ _,(y _ u).2,?_⟩
    have a := p.parts w t
    rw [← add_sum_erase _ _ u,← add_assoc,add_right_comm] at a
    rw [sub_eq_iff_eq_add.mpr a.symm, mulVec_add,mulVec_sum]
    exact (p.apart m (piece_supp _ _)).add (.total _ (fun j q =>
      g j (mem_of_mem_erase q) (mem_erase.mp q).1))
  refine ⟨0,fun _ _ => rfl,dotProduct_zero _,?_⟩
  rw [sub_zero,← p.parts w t,mulVec_add,mulVec_sum]
  exact (p.apart m (piece_supp _ _)).add (.total _ (fun j q =>
    g j q (fun a => u (a ▸ q))))

theorem stage (m : i ∈ T) :
    Stage h B D (heads B D U A M) (A i) (selected D (A i)) (direction B D A M i) := by
  refine ⟨p.active _ m,p.section_clean m,rfl,?_,?_,fun _ => p.separate m⟩
  · by_cases n : i ∈ M
    · exact Or.inr ⟨p.used i n,if_pos n⟩
    exact Or.inl ⟨p.vanished m n,if_neg n⟩
  intro v y
  exact (p.source m v y).imp_right fun b => b.2.trans (if_pos b.1).symm

theorem old (m : i ∈ T) (u : i ∉ M) :
    Stage h B D (heads B D U A M) (A i) ∅ 0 := by
  simpa [direction,u,p.vanished m u] using p.stage m

end Cut
end FastLDMI.Arms.Restore
