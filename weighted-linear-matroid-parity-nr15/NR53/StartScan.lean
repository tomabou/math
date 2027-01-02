import NR53.Flare

/-! Preserve the first-contact equation. A true component touched
for the first time has no contributing confirmed direction inside.
All nonzero coefficients of its equation are therefore reached at
the same step. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs.Board
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {M : Table F H I}
  {r : I → F} {p : H → I} {k : H} {n : ℕ}

omit [Fintype U] in
theorem fire_le (a : ∀ k, (M k).time < n) (k : H) : (R.fire M r p n k).time ≤ n := by
  unfold fire; split
  · exact le_rfl
  · exact (a k).le

omit [Fintype U] in
theorem hit_live (d : 0 < n) (e : R.Hits r k) : (R.fire M r p n k).live := by
  by_cases u : (M k).live
  · rw [stays u]; exact u
  · rw [born (show R.ignites M r k from ⟨u,e⟩)]; exact d

variable (b : Board E M) (a : ∀ k, (M k).time < n) (s : Signal E M r)
include b a

theorem fire_before (k : H) (i : I) (w : (R.fire M r p n k).live)
    (v : ¬(R.fire M r p n (R.ofAxis i)).live ∨
      (R.fire M r p n k).time < (R.fire M r p n (R.ofAxis i)).time) :
    (R.fire M r p n k).entry i = 0 := by
  by_cases q : R.ignites M r k
  · rw [born q] at v ⊢
    have e := v.resolve_right (not_lt.mpr (fire_le a _))
    by_contra u
    exact e (hit_live (Nat.zero_le _ |>.trans_lt (a k)) ⟨i,rfl,u⟩)
  · rw [show R.fire M r p n k = M k from ite_eq_right q] at w v ⊢
    apply b.before _ _ w
    by_cases u : (M (R.ofAxis i)).live
    · rw [stays u] at v
      exact v
    · exact Or.inl u

include s
theorem fire_first (k : H) (i : I) (t : (R.fire M r p n k).live) (f : E.full k)
    (u : E.row k i ≠ 0) :
    (R.fire M r p n (R.ofAxis i)).live ∧
    (R.fire M r p n (R.ofAxis i)).time ≤ (R.fire M r p n k).time ∧
    E.proportional k (R.fire M r p n (R.ofAxis i)).entry := by
  by_cases old : (M k).live
  · obtain ⟨m,v,e⟩ := b.first _ _ old f u
    rw [stays old,stays m]
    exact ⟨m,v,e⟩
  have h : R.ignites M r k := by
    by_contra e
    rw [fire,ite_eq_right e] at t
    exact old t
  rw [born h]
  by_cases z : ∃ l, E.together k l ∧ (M l).live
  · obtain ⟨l,e,y⟩ := z
    obtain ⟨m,v,x⟩ := b.first l i y ((E.same e).mp f) (by rwa [← E.agree e])
    rw [stays m]
    exact ⟨m,(a _).le,E.prop_change (E.eqv.symm e) x⟩
  have fr : ∀ l, E.together k l → ¬(M l).live := fun l q m => z ⟨l,q,m⟩
  have m := s.fresh k fr f h.2
  have e := E.atom u
  have y : r i ≠ 0 := by
    obtain ⟨d,o,l⟩ := m
    rw [l i e]; exact mul_ne_zero o u
  have v : R.ignites M r (R.ofAxis i) := ⟨fr _ e,i,rfl,y⟩
  rw [born v]
  exact ⟨Nat.zero_le _ |>.trans_lt (a k),le_rfl,m⟩

end

/-! Validity of one simultaneous activation. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {M : Table F H I}
  {r : I → F} {p : H → I} {n : ℕ}

theorem activation (b : Board E M) (a : ∀ k, (M k).time < n) (s : Signal E M r)
    (q : R.Picks r p) : Board E (R.fire M r p n) := by
  refine ⟨?_,?_,?_,?_,?_,b.fire_before a,?_,?_,?_,?_,b.fire_first a s⟩
  · intro k
    rw [b.same_head q]
    by_cases e : (M k).live
    · rw [stays e,stays (show (M (R.leader M k)).live by rw [b.anchor]; exact e),b.anchor]
    · rw [b.alone k (fun w => e (b.touched k w))]
  · intro k
    rw [b.same_head q]
    unfold fire
    split
    next h => exact fun _ => b.alone _ (fun w => h.1 (b.touched _ w))
    · exact b.alone k
  · intro k
    unfold fire; split
    · exact fun _ => Nat.zero_le _ |>.trans_lt (a k)
    · exact b.touched k
  · intro k
    unfold fire; split
    next h => exact fun _ => q.hit _ h.2
    · exact b.nonzero k
  · intro k
    unfold fire; split
    · exact fun _ u => not_ne_iff.mp u
    · exact b.narrow k
  · intro k l
    unfold fire
    split <;> split
    · exact fun _ => rfl
    · exact fun h => False.elim ((a l).ne h.symm)
    · exact fun h => False.elim ((a k).ne h)
    · exact b.equal k l
  · intro k; rw [b.same_head q]; exact b.refines k
  · intro k
    unfold fire; split
    next h =>
      obtain ⟨i,e,w⟩ := h.2
      exact fun _ t => w (s.dark i (by rwa [e]))
    · exact b.bright k
  · intro k
    unfold fire; split
    · intro h; by_contra u; exact h (s.hub k u)
    · exact b.large k

end

end NR53.Skew.Hubs.Board
