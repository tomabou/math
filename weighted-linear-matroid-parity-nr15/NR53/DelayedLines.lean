import NR53.DelayedFacts

/-! The preceding parent never sees an already issued member of its own group. This yields the gate equation and the quiescence certificate. -/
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

namespace Frame
variable (b : Frame E M L σ)

include b

theorem located (u : L.used i) : E.onPart (R.ofAxis i) (L.v i) := by
  intro j h
  by_contra m
  exact h (b.same (b.inner _ u _ m).symm)

theorem between (u : L.used i) (v : L.used j)
    (d : M (R.ofAxis i) ≠ M (R.ofAxis j)) : L.v i ⬝ᵥ D.B *ᵥ L.v j = 0 :=
  by_contra fun h => d (b.linked i u j v h)

theorem nonzero (d : (M k).live) : (M k).entry (M k).pin ≠ 0 :=
  (b.parent _ d).hit

theorem before (d : (M k).live) (v : Notice D L σ t x) (e : t < (M k).time) :
    x (M k).pin = 0 :=
  by_contra fun a => e.not_ge ((b.parent _ d).min _ _ v a)

theorem gate (u : L.used i) : (M (R.ofAxis i)).entry ⬝ᵥ L.v i = 0 := by
  rcases (b.parent _ (b.permits _ u).1).issued with ⟨_,e⟩|⟨j,h,l,e⟩
  · rw [e]; exact b.source u
  rw [e,dotProduct_comm]
  apply b.between u h
  intro p
  have m := b.early _ h
  rw [l,p] at m
  exact (Nat.lt_irrefl _ m)

theorem signal (u : Notice D L σ t x) : Signal E M x := by
  rcases u with ⟨_,rfl⟩|⟨i,h,_,rfl⟩
  · exact Hubs.source _ _
  exact Hubs.signal (b.permits _ h).1 (b.located h) (b.space _ h)

theorem quiet (p : ∀ i, L.used i → Inside A (L.v i))
    (t : ∀ i ∈ A, R.permits M i → L.used i)
    (h : ∀ k, (M k).live → ¬(M k).wide → R.hub k ∈ A)
    (n : ∀ i ∈ A, ¬(M (R.ofAxis i)).live → ∀ t y, Notice D L σ t y → y i = 0) :
    Quiet R M L A := by
  refine ⟨b.anchor,b.alone,b.touched,fun _ => b.nonzero,b.inner,fun _ => b.gate,b.basis,
    b.narrow,fun _ => b.source,fun _ u _ v => b.between u v,?_,p,t,h⟩
  exact fun i e d => ⟨n i e d 1 _ (.inl ⟨rfl,rfl⟩),
    fun j v => n i e d _ _ (.inr ⟨j,v,rfl,rfl⟩)⟩

end Frame

/-! Activate exactly one original part and designate any one of its touched coordinates. This operation deliberately permits earlier contacts on other coordinates of the same part. -/
section

def wake (R : Hubs D H) (M : Table F H I) (i : I) (t : ℕ) (x : I → F) : Table F H I :=
  fun k => if k = R.ofAxis i then ⟨i,t,i = R.hub k,x⟩ else M k

theorem wake_here : wake R M i t x (R.ofAxis i) =
    ⟨i,t,i = R.hub (R.ofAxis i),x⟩ := ite_eq_left rfl

theorem wake_away (e : k ≠ R.ofAxis i) : wake R M i t x k = M k := ite_eq_right e

theorem wake_live (c : ¬(M (R.ofAxis i)).live) (v : (M k).live) :
    wake R M i t x k = M k :=
  wake_away (fun h => c (h ▸ v))

namespace Frame
variable (b : Frame E M L σ)
include b

theorem wake_leader (c : ¬(M (R.ofAxis i)).live) (k : H) :
    R.leader (wake R M i t x) k = R.leader M k := by
  by_cases h : k = R.ofAxis i
  · subst k
    rw [b.alone _ (mt (b.touched _) c),leader,wake_here]
  · rw [leader,wake_away h];rfl

theorem wake_sheet (c : ¬(M (R.ofAxis i)).live) (u : First D L σ i t x) :
    Sheet E (wake R M i t x) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [b.wake_leader c]
    by_cases h : k = R.ofAxis i
    · subst k
      rw [b.alone _ (mt (b.touched _) c)]
    have d : R.leader M k ≠ R.ofAxis i := by
      intro l
      have y := b.anchor k
      rw [l] at y
      exact h (b.dead c y).symm
    rw [wake_away h,wake_away d,b.anchor]
  · intro k
    rw [b.wake_leader c]
    by_cases h : k = R.ofAxis i
    · subst k;exact fun _ => b.alone _ (mt (b.touched _) c)
    · rw [wake_away h];exact b.alone k
  · intro k
    by_cases h : k = R.ofAxis i
    · subst k;rw [wake_here];exact fun _ => b.pos u.issued
    rw [wake_away h];exact b.touched k
  · intro k
    by_cases h : k = R.ofAxis i
    · subst k;rw [wake_here];exact fun _ m => Ne.symm m
    rw [wake_away h];exact b.distinct k
  · intro k;rw [b.wake_leader c];exact b.refines k
  · intro k
    by_cases h : k = R.ofAxis i
    · subst k;exact fun _ e => u.hit ((b.signal u.issued).dark _ e)
    rw [wake_away h];exact b.bright k
  · intro k
    by_cases h : k = R.ofAxis i
    · subst k;rw [wake_here]
      intro d
      by_contra e
      exact u.hit ((congrArg x d).trans ((b.signal u.issued).hub _ e))
    rw [wake_away h];exact b.large k

end Frame

end

/-! Activation leaves all cells occupied by committed vectors intact, preserving the entire delayed frame. -/
namespace Frame
variable (b : Frame E M L σ)

include b

theorem woken (c : ¬(M (R.ofAxis i)).live) (u : First D L σ i t x) :
    Frame E (wake R M i t x) L σ := by
  have e (j : I) (a : L.used j) :
      wake R M i t x (R.ofAxis j) = M (R.ofAxis j) := wake_live c (b.permits _ a).1
  refine ⟨b.wake_sheet c u,b.toBook,?_,?_,?_,?_,?_,?_⟩
  · intro k
    by_cases h : k = R.ofAxis i
    · subst k;rw [wake_here];exact fun _ => u
    rw [wake_away h];exact b.parent k
  · intro j a;simp only [Hubs.permits,e j a];exact b.permits _ a
  · intro j a;rw [e j a];exact b.early _ a
  · intro j a l h
    have v := b.inner _ a _ h
    have m : (M (R.ofAxis l)).live := v.symm ▸ (b.permits _ a).1
    rw [e j a,wake_live c m,v]
  · intro j a;rw [e j a];exact b.narrow _ a
  · intro j a l f h;rw [e j a,e l f,b.linked _ a _ f h]

end Frame

end Delayed

end NR53.Skew.Hubs
