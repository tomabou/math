import GMP.Panels.PfEdge

/-!
# Forgetting the orientation of a marked edge
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

def touch (M : Finset (V × V)) (x y : V) : Prop := (x,y) ∈ M ∨ (y,x) ∈ M

instance (M : Finset (V × V)) (x y : V) : Decidable (touch M x y) := by unfold touch; infer_instance

theorem seen (h : OnSupport t U M) (m : touch M x y) : Adj t.A x y ∧ x ∈ U ∧ y ∈ U := by
  rcases m with m|m
  · obtain ⟨a,l,r⟩ := h.2 _ m
    exact ⟨.inl a,l,r⟩
  · obtain ⟨a,r,l⟩ := h.2 _ m
    exact ⟨.inr a,l,r⟩

omit [DecidableEq V] in
theorem reverse (m : touch M x y) : touch M y x := Or.symm m

theorem different (h : OnSupport t U M) (m : touch M x y) (n : touch M x z) : y = z := by
  by_contra ne
  rcases m with m|m <;> rcases n with n|n
  · exact (h.exclusive m n (by simp [Ne.symm ne]) (.inl rfl)).1 rfl
  · exact (h.exclusive m n (fun e => ne ((congrArg Prod.snd e).symm.trans
      (congrArg Prod.fst e).symm)) (.inl rfl)).2 rfl
  · exact (h.exclusive m n (fun e => ne ((congrArg Prod.fst e).symm.trans
      (congrArg Prod.snd e).symm)) (.inr rfl)).1 rfl
  · exact (h.exclusive m n (by simp [Ne.symm ne]) (.inr rfl)).2 rfl

theorem incident (h : OnSupport t U M) (m : x ∈ U) : ∃ y, touch M x y := by
  by_contra no
  have empty : degree M x = 0 := by
    apply sum_eq_zero
    intro e me
    have l : x ≠ e.1 := fun a => no ⟨e.2,.inl (by simpa [a])⟩
    have r : x ≠ e.2 := fun a => no ⟨e.1,.inr (by simpa [a])⟩
    simp [l,r]
  rw [h.1 x,hit,ite_eq_left m] at empty
  exact one_ne_zero empty

variable [Fintype V]

noncomputable def marked (t : State V Bit) (U : Finset V) (x y : V) : Bit :=
  ∑ M ∈ terms t U, if touch M x y then 1 else 0

theorem mark (bi : Bipartite base t.A) (l : x ∈ U) (r : y ∈ U) :
    marked t U x y = bit t.A x y * value t ((U.erase x).erase y) := by
  have both (u v : V) (b : base u = true) : marked t U u v = through t U (u,v) := by
    rw [marked,through,← sum_boole]
    apply sum_congr rfl
    intro M m
    have off : (v,u) ∉ M := fun e =>
      Bool.noConfusion (b.symm.trans (bi _ _ ((mem_terms.mp m).2 _ e).1).2)
    simp [touch,off]
  by_cases adj : Adj t.A x y
  · rw [bit_one adj,one_mul]
    have ne : x ≠ y := fun e => bi.flip adj (congrArg _ e)
    rcases adj with a|a
    · rw [both _ _ (bi _ _ a).1,edge a ne l r]
    · have sym : marked t U x y = marked t U y x := by simp [marked,touch,or_comm]
      rw [sym,both _ _ (bi _ _ a).1,edge a ne.symm r l,erase_right_comm]
  · rw [GMP.Search.Physical.zero adj,zero_mul,marked]
    exact sum_eq_zero fun M m =>
      ite_eq_right (fun e => adj (seen (mem_terms.mp m) e).1)

theorem expand (bi : Bipartite base t.A) (l : x ∈ U) :
    value t U = ∑ y ∈ U.erase x, bit t.A x y * value t ((U.erase x).erase y) := by
  rw [Pf.sum]
  have h := fun y (r : y ∈ U.erase x) => mark bi l (mem_of_mem_erase r)
  rw [← sum_congr (rfl : U.erase x = _) h]
  unfold marked
  rw [sum_comm]
  apply sum_congr rfl
  intro M m
  obtain ⟨y,hit⟩ := incident (mem_terms.mp m) l
  obtain ⟨a,_,r⟩ := seen (mem_terms.mp m) hit
  have hy : y ∈ U.erase x := mem_erase.mpr ⟨fun e => bi.flip a (congrArg base e.symm),r⟩
  rw [sum_eq_single_of_mem y hy,ite_eq_left hit]
  exact fun z _ ne => ite_eq_right (fun n => ne (different (mem_terms.mp m) n hit))

end GMP.Panels.Pf
