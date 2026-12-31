import NR53.DelayedFacts
import NR53.DelayedPressure
import NR53.Direction

/-! Appending one committed direction can never change a parent already chosen by the scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

section

def Fresh (L : Posted F I) (σ : I → ℕ) (n : ℕ) :=
  1 < n ∧ ∀ j, L.used j → σ j < n

theorem Fresh.lt (f : Fresh L σ n) (g : Notice D L σ t x) : t < n := by
  rcases g with ⟨rfl,_⟩|⟨j,u,rfl,_⟩
  · exact f.1
  · exact f.2 j u

omit [Field F] [Fintype I] in
theorem stay (c : ¬L.used i) (v : L.used j) : Function.update σ i n j = σ j :=
  Function.update_of_ne (show j ≠ i by rintro rfl; exact c v) ..

theorem Notice.more (g : Notice D L σ t x) (c : ¬L.used i) :
    Notice D (L.add i y) (Function.update σ i n) t x := by
  rcases g with e|⟨j,v,rfl,rfl⟩
  · exact .inl e
  exact .inr ⟨j,.inr v,stay c v,by rw [L.same c v]⟩

theorem Notice.less (g : Notice D (L.add i y) (Function.update σ i n) t x)
    (c : ¬L.used i) (d : t < n) : Notice D L σ t x := by
  rcases g with e|⟨j,h,r,u⟩
  · exact .inl e
  rcases h with rfl|v
  · rw [Function.update_self] at r; exact (d.ne r.symm).elim
  rw [stay c v] at r
  rw [L.same c v] at u
  exact .inr ⟨j,v,r,u⟩

theorem First.more (g : First D L σ j t x) (c : ¬L.used i) (f : Fresh L σ n) :
    First D (L.add i y) (Function.update σ i n) j t x := by
  refine ⟨g.issued.more c,g.hit,?_⟩
  intro m z u a
  rcases lt_or_ge m n with d|d
  · exact g.min _ _ (u.less c d) a
  · exact (f.lt g.issued).le.trans d

end

/-! P.20. Candidate after all forced parent merges. If the true earliest contact precedes this parent it vanishes at both terms of the candidate. Otherwise it gives exactly the normalization used by the algorithm. -/
namespace Frame
variable (b : Frame E M L σ)

section

include b

theorem anchored (i : I) : E.onPart (R.ofAxis i) (R.ray M i) := by
  intro j h
  by_contra q
  exact h (b.same (b.supports _ _ q).symm)

theorem orth (h : (M (R.ofAxis i)).live) (a : E.full (R.ofAxis i)) 
    (s : ¬Pressure D R M L σ i) :
    E.row (R.ofAxis i) ⬝ᵥ R.ray M i = 0 := by
  let k := R.ofAxis i
  by_cases w : E.proportional k (M k).entry
  · obtain ⟨d,p,q⟩ := w
    have e := (M k).orth (b.nonzero h) i
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
      q i (E.eqv.refl _),q _ (b.refines k)] at e
    change E.row k ⬝ᵥ (M k).fix i = 0
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
      q i (E.eqv.refl _),q _ (b.refines k)]
    apply (mul_eq_zero.mp ?_).resolve_left p
    rw [mul_sub,mul_left_comm]
    exact e
  · obtain ⟨t,x,m,⟨d,p,q⟩,v,_⟩ := b.entrance h a
    have l : t < (M k).time := lt_of_le_of_ne v (by
      intro u
      rw [u] at m
      exact w (by rw [← b.notice_unique m (b.parent _ h).issued];exact ⟨d,p,q⟩))
    have r : E.row k i = 0 := by
      have e : x i = 0 := by_contra fun y => s ⟨t,x,m,l,y⟩
      rw [q _ (E.eqv.refl k)] at e
      exact (mul_eq_zero.mp e).resolve_left p
    have u : E.row k (M k).pin = 0 := by
      have e := b.before h m l
      rw [q _ (b.refines k)] at e
      exact (mul_eq_zero.mp e).resolve_left p
    change E.row k ⬝ᵥ (M k).fix i = 0
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,r,u,smul_zero,sub_zero]

theorem issue (u : R.permits M i) (s : ¬Pressure D R M L σ i) :
    R.ray M i ∈ R.W univ D.c := by
  by_cases a : E.full (R.ofAxis i)
  · exact E.in_space a (b.anchored i) (b.orth u.1 a s)
  · have p := u.2
    rw [ite_eq_right (mt (b.large _) a)] at p
    have v : (M (R.ofAxis i)).entry i = 0 :=
      by_contra fun t => a (b.full_input u (b.parent _ u.1).issued t)
    rw [ray,Cell.fix,v,zero_div,zero_smul,sub_zero]
    exact p.symm ▸ E.pivot_member a (b.bright _ u.1)

end

/-! Appending a ray at a fresh index and time preserves triangularity, sparse support and membership, all at once. -/
section

include b

theorem book_next (p : R.permits M i) (s : ¬Pressure D R M L σ i)
    (c : ¬L.used i) (f : Fresh L σ n) :
    Book E (L.add i (R.ray M i)) (Function.update σ i n) := by
  have e := b.passive (R.ofAxis i)
  have w : i ≠ (M (R.ofAxis i)).pin := fun h => e (by rwa [← h])
  refine ⟨?_,?_,?_,b.basis.next c _ ⟨_,_,fun h => e (b.permits _ h),w,rfl⟩,?_⟩
  · rintro j (rfl|h)
    · rw [Function.update_self];exact f.1
    · rw [stay c h];exact b.order _ h
  · rintro j (rfl|h) l (rfl|a) d
    · rfl
    · rw [Function.update_self,stay c a] at d;exact ((f.2 _ a).ne d.symm).elim
    · rw [Function.update_self,stay c h] at d;exact ((f.2 _ h).ne d).elim
    · rw [stay c h,stay c a] at d;exact b.unique h a d
  · rintro j (rfl|h)
    · rw [Posted.fresh];exact b.issue p s
    · rw [L.same c h];exact b.space _ h
  · rintro j (rfl|h)
    · rw [Posted.fresh];exact ⟨_,_,w,rfl⟩
    · rw [L.same c h];exact b.sparse _ h

theorem post (p : R.permits M i)
    (c : ¬L.used i) (f : Fresh L σ n) :
    let G := L.add i (R.ray M i)
    (∀ j, G.used j → R.permits M j) ∧
    (∀ j, G.used j → ∀ l, G.v j l ≠ 0 → M (R.ofAxis l) = M (R.ofAxis j)) ∧
    (∀ j, G.used j → E.onPart (R.ofAxis j) (G.v j)) ∧
    (∀ j, G.used j → (M (R.ofAxis j)).time < Function.update σ i n j) := by
  refine ⟨fun _ u => u.elim (by rintro rfl; exact p) (b.permits _),?_,?_,?_⟩
  · rintro j (rfl|h)
    · rw [Posted.fresh];exact b.supports _
    · rw [L.same c h];exact b.inner _ h
  · rintro j (rfl|h)
    · rw [Posted.fresh];exact b.anchored _
    · rw [L.same c h];exact b.located h
  · rintro j (rfl|h)
    · rw [Function.update_self];exact f.lt (b.parent _ p.1).issued
    · rw [stay c h];exact b.early _ h

end

end Frame

end Delayed

end NR53.Skew.Hubs
