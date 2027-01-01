import FastLDMI.Arms.Restore.Cut

/-! # Decomposing a correction into its source, tail and packet components -/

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


omit [Fintype V] in
theorem piece_id {i : V} (a : i ∈ D) : piece D x i = x i := if_pos a

omit [Fintype V] in
theorem piece_zero {i : V} (a : i ∉ D) : piece D x i = 0 := if_neg a

theorem piece_swap : piece s x ⬝ᵥ y = x ⬝ᵥ piece s y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases m : i ∈ s <;> simp [piece,m]


namespace Cut
variable (p : Cut h B S D F U A T M)
include p

omit [DecidableEq I] in
theorem vanished (m : i ∈ T) (a : i ∉ M) : selected D (A i) = ∅ :=
  not_nonempty_iff_eq_empty.mp (fun g => a ((p.touched i m).mpr g))

omit [DecidableEq I] in
theorem parts (w : Supp D x) (b : Away F x) :
    piece U x + ∑ i ∈ M, piece (selected D (A i)) x = x := by
  ext v
  rw [Pi.add_apply,Finset.sum_apply]
  have z (i) (m : i ∈ M) (n : v ∈ selected D (A i)) :
      v ∉ U ∧ (∀ j ∈ M, j ≠ i → v ∉ selected D (A j)) := by
    have y := (mem_inter.mp n).1
    refine ⟨disjoint_left.mp (p.outside _ (p.via m)).symm y,fun j k e r => ?_⟩
    exact disjoint_left.mp (p.disjoint _ (p.via k) _ (p.via m) e) (mem_inter.mp r).1 y
  by_cases e : ∃ i ∈ M, v ∈ selected D (A i)
  · obtain ⟨i,m,n⟩ := e
    have q := z _ m n
    rw [sum_eq_single_of_mem _ m (fun j k e => piece_zero (q.2 j k e)),
      piece_zero q.1,zero_add,piece_id n]
  push Not at e
  rw [sum_eq_zero (fun i m => piece_zero (e i m)),add_zero]
  by_cases u : v ∈ U
  · exact piece_id u
  rw [piece_zero u]
  symm
  by_cases n : v ∈ D
  · rcases mem_union.mp (p.domain n) with g|s
    · exact b _ g
    obtain ⟨i,m,k⟩ := mem_biUnion.mp ((mem_union.mp (p.full s)).resolve_left u)
    have z : v ∈ selected D (A i) := mem_inter.mpr ⟨k,n⟩
    exact (e _ ((p.touched _ m).mpr ⟨v,z⟩) z).elim
  exact w _ n

theorem source (m : i ∈ T) (v : V → K) (w : v ∈ heads B D U A M) :
    (A i).off (B *ᵥ v) ∨ (i ∈ M ∧ B *ᵥ v = wire B (A i) (selected D (A i))) := by
  obtain ⟨l,rfl⟩ := w
  rcases l with l|k
  · left
    rw [columns,unit_column p.clean.alt]
    exact (p.close _ m _ l.property).smul _
  by_cases b : k.val = i
  · subst i;exact Or.inr ⟨k.property,rfl⟩
  exact Or.inl (p.orth _ (p.via k.property) _ m b _ (p.interior k.property))

theorem tail (v : V → K) (w : v ∈ heads B D U A M) : Away U (B *ᵥ v) := by
  obtain ⟨l,rfl⟩ := w
  intro j k
  rcases l with l|i
  · change B j ⬝ᵥ Star.unitVec K l.val = _
    rw [Star.dot_unit]
    exact p.clean.internal (p.last k) (p.ends _ l.property _ k)
  exact (p.close _ (p.via i.property) _ k).silent (p.interior i.property)

omit [DecidableEq I] in
theorem apart (m : i ∈ T) (b : Supp U x) : (A i).off (B *ᵥ x) := by
  apply (p.active _ m).off_of
  intro v k
  rw [dotProduct_comm,Star.alternate p.clean.alt,
    zero_dot (y := B *ᵥ v) b (fun l j => (p.close _ m _ j).silent k),neg_zero]

end Cut
end FastLDMI.Arms.Restore
