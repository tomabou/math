import GMP.Panels.PfSubstitute

/-!
# Contracting a family of disjoint odd cells

A cell may have its projected cofactor tested against any remainder
whose omitted positions can still be covered. This makes it possible
to contract active shells in arbitrary order.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I]
  {t : State V Bit} {U W X : Finset V} {C : Matrix I V Bit}
  {F : I → Finset V} {S : Finset I} {x : V} {i j : I} {base : V → Bool}

structure Replaceable (t : State V Bit) (U X : Finset V) (c : V → Bit) : Prop where
  support : ∀ x, c x ≠ 0 → co t X x ≠ 0
  step : ∀ W, Piece t U W → X ⊆ W →
    value t W = ∑ x, c x * value t (insert x (W \ X))

theorem Replaceable.restrict {c : V → Bit} (h : Replaceable t U X c)
    (p : Piece t U W) : Replaceable t W X c :=
  ⟨h.support,fun _ d => h.step _ (p.trans d)⟩

structure Bundle (t : State V Bit) (U : Finset V) (C : Matrix I V Bit)
    (F : I → Finset V) (S : Finset I) : Prop where
  full : ∀ x, x ∈ U ↔ ∃ i, x ∈ F i
  apart : ∀ i j x, x ∈ F i → x ∈ F j → i = j
  ready : ∀ i ∈ S, Replaceable t U (F i) (C i)
  fixed : ∀ i ∉ S, ∃ x, F i = {x} ∧ ∀ y, C i y = atom x y

namespace Bundle

variable (b : Bundle t U C F S)
include b

omit [DecidableEq I] in
theorem subset (i : I) : F i ⊆ U := fun x m => (b.full x).mpr ⟨i,m⟩

omit [DecidableEq I] in
theorem take (m : i ∈ S) (nz : C i x ≠ 0) :
    Piece t U (insert x (U \ F i)) := by
  have cover : F i ∪ U \ F i = U := union_sdiff_of_subset (b.subset i)
  have d := Piece.select (Y := U \ F i) disjoint_sdiff_self_right ((b.ready i m).support x nz)
  rwa [cover] at d

theorem restrict (m : i ∈ S) (nz : C i x ≠ 0) :
    Bundle t (insert x (U \ F i)) (lay C i x) (Function.update F i {x}) (S.erase i) := by
  have p := b.take m nz
  have mx := (exposed ((b.ready _ m).support _ nz)).1
  have rest (j : I) (ne : j ≠ i) {y} (mem : y ∈ F j) : y ∈ U \ F i :=
    mem_sdiff.mpr ⟨b.subset j mem,fun v => ne (b.apart j i y mem v)⟩
  have sub (j y) (mem : y ∈ Function.update F i {x} j) : y ∈ F j := by
    by_cases eq : j = i
    · subst j
      obtain rfl : y = x := by simpa using mem
      exact mx
    · rwa [Function.update_of_ne eq] at mem
  constructor
  · intro y
    constructor
    · intro mem
      rcases mem_insert.mp mem with rfl|u
      · exact ⟨i,by simp⟩
      obtain ⟨j,mj⟩ := (b.full _).mp (mem_sdiff.mp u).1
      have ne : j ≠ i := fun e => (mem_sdiff.mp u).2 (e ▸ mj)
      exact ⟨j,by rwa [Function.update_of_ne ne]⟩
    · rintro ⟨j,mj⟩
      by_cases ne : j = i
      · subst j; simp at mj; simp [mj]
      exact mem_insert_of_mem (rest j ne (sub _ _ mj))
  · intro j k y l r
    exact b.apart _ _ _ (sub j y l) (sub k y r)
  · intro j mj
    obtain ⟨ne,g⟩ := mem_erase.mp mj
    have eq : lay C i x j = C j := by funext y; exact ite_eq_right ne
    rw [eq,Function.update_of_ne ne]
    exact (b.ready j g).restrict p
  · intro j mj
    by_cases ne : j = i
    · subst j; exact ⟨x,by simp,fun _ => by simp [lay]⟩
    obtain ⟨z,g,u⟩ := b.fixed j (fun q => mj (mem_erase.mpr ⟨ne,q⟩))
    exact ⟨z,by rwa [Function.update_of_ne ne],fun y => by simp [lay,ne,u]⟩

end Bundle
end GMP.Panels.Pf
