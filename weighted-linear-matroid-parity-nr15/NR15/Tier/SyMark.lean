import NR15.Tier.SyState
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

theorem value_ne {a : Arc F} :
    value a r t ≠ 0 ↔ slack a r t = 0 ∧ probe a.2 r.2 ≠ 0 := by
  simp [value]

theorem Hit.witness (w : Hit A t r) :
    ∃ i < A.1, slack (A.2 i) r t = 0 ∧ probe (A.2 i).2 r.2 ≠ 0 := by
  simpa only [Hit,value_ne] using w

theorem missed : ¬Hit A t r ↔ ∀ i < A.1, value (A.2 i) r t = 0 := by simp [Hit]

theorem weak_fst : Weak A s 1 0 ↔ ¬Hit A (time s) (left s) := by simp [Weak,Hit]
theorem weak_snd : Weak A s 0 1 ↔ ¬Hit A (time s) (right s) := by simp [Weak,Hit]

theorem Weak.eval (q : Weak A s (-x) 1) (h : i < A.1) :
    value (A.2 i) (right s) (time s) = x*value (A.2 i) (left s) (time s) := by
  have m := q i h
  rw [one_mul,neg_mul,add_comm,← sub_eq_add_neg,sub_eq_zero] at m
  exact m

theorem Weak.same (q : Weak A s (-x) 1) (w : Hit A (time s) (left s)) (e : x ≠ 0) :
    (left s).1 = (right s).1 := by
  obtain ⟨i,u,v⟩ := w
  have m : value (A.2 i) (right s) (time s) ≠ 0 := by
    rw [q.eval u]
    exact mul_ne_zero e v
  have a := (value_ne.mp v).1
  have b := (value_ne.mp m).1
  unfold slack at a b;omega

theorem Weak.unique (q : Weak A s (-x) 1) (w : Hit A (time s) (left s)) (e : Weak A s (-y) 1) :
    x = y := by
  obtain ⟨i,u,v⟩ := w
  exact mul_right_cancel₀ v ((q.eval u).symm.trans (e.eval u))

theorem Weak.room (q : Weak A s x y) (e : x ≠ 0 ∨ y ≠ 0) : Room A s := ⟨_,_,e,q⟩
theorem Weak.room₁ (q : Weak A s x 1) : Room A s := q.room (.inr one_ne_zero)
theorem Weak.room₂ (q : Weak A s 1 y) : Room A s := q.room (.inl one_ne_zero)

theorem Pick.out (a : Pick A s g) : g.1 = 3 ↔ ¬Room A s := by
  cases a with
  | sleep w q => exact iff_of_false (by simp) (not_not.mpr (weak_fst.mpr w).room₂)
  | fall w q => exact iff_of_false (by simp) (not_not.mpr (weak_fst.mpr w).room₂)
  | grow x w q => exact iff_of_false (by simp) (not_not.mpr q.room₁)
  | enter z => exact iff_of_true rfl z

theorem Pick.unique (a : Pick A s g) (b : Pick A s h) : g = h := by
  have z := a.out.trans b.out.symm
  cases a <;> cases b <;> simp at * <;> try contradiction
  exact Weak.unique (by assumption) (by assumption) (by assumption)

theorem Solid.free (q : Solid A s) (y : (left s).1 = (right s).1) : coil s = (0,0) := by
  have d : (coil s).1 = 0 := by
    by_contra b
    have := q.high (Nat.pos_of_ne_zero b)
    omega
  exact Prod.ext d (q.flat d)

end NR15.Solo
