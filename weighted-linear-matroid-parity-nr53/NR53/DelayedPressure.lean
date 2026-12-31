import NR53.DelayedFacts
import NR53.DelayedLines

/-! An activation can select any touched coordinate. Prove it has an earliest parent, and isolate the signals from outside a given true component. -/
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

def Heard (D : Family F I U) (L : Posted F I) (σ : I → ℕ) (i : I) :=
  ∃ t x, Notice D L σ t x ∧ x i ≠ 0

theorem first_of (p : Heard D L σ i) : ∃ t x, First D L σ i t x := by
  let B := {t | ∃ x, Notice D L σ t x ∧ x i ≠ 0}
  have a : B.Nonempty := p
  obtain ⟨x,u,d⟩ := Nat.sInf_mem a
  exact ⟨sInf B,x,u,d,fun m y t b => csInf_le (OrderBot.bddBelow B) ⟨y,t,b⟩⟩

def Outer (E : R.Resolution) (L : Posted F I) (σ : I → ℕ) (k : H)
    (t : ℕ) (x : I → F) :=
  (t = 1 ∧ x = D.c) ∨
    ∃ j, L.used j ∧ σ j = t ∧ x = D.B *ᵥ L.v j ∧ ¬E.together k (R.ofAxis j)

theorem Outer.notice (h : Outer E L σ k t x) : Notice D L σ t x := by
  rcases h with e|⟨j,p,q,u,_⟩
  · exact .inl e
  · exact .inr ⟨j,p,q,u⟩

theorem inner_of (u : Notice D L σ t x) (a : ¬Outer E L σ k t x) :
    ∃ j, L.used j ∧ σ j = t ∧ x = D.B *ᵥ L.v j ∧ E.together k (R.ofAxis j) := by
  rcases u with d|⟨j,p,q,r⟩
  · exact (a (.inl d)).elim
  exact ⟨j,p,q,r,by by_contra m;exact a (.inr ⟨j,p,q,r,m⟩)⟩

/-! P.20.1. A group with minimum parent time in its true component has an external parent. That signal is proportional to the genuine equation, including on dormant original parts. -/
namespace Frame
variable (b : Frame E M L σ)

include b

theorem outer_line (a : E.full k) (e : Outer E L σ k t x)
    (v : E.together k (R.ofAxis i)) (d : x i ≠ 0) : E.proportional k x := by
  refine E.full_signal a ?_ v d
  rcases e with ⟨_,rfl⟩|⟨j,u,_,rfl,h⟩
  · exact fun z m n => (dotProduct_comm ..).trans (E.source _ (E.in_space a m n))
  exact E.separate a _ (b.space _ u) (E.on_off (b.located u) h)

theorem root (p : (M k).live) :
    ∃ l, E.together k l ∧ (M l).live ∧ Outer E L σ k (M l).time (M l).entry ∧
      ∀ j, E.together k j → (M j).live → (M l).time ≤ (M j).time := by
  let T := {n | ∃ j, E.together k j ∧ (M j).live ∧ (M j).time = n}
  have a : T.Nonempty := ⟨_,k,E.eqv.refl _,p,rfl⟩
  obtain ⟨l,g,v,d⟩ := Nat.sInf_mem a
  have e (j) (w : E.together k j) (h : (M j).live) : (M l).time ≤ (M j).time := by
    rw [d];exact csInf_le (OrderBot.bddBelow T) ⟨j,w,h,rfl⟩
  refine ⟨l,g,v,?_,e⟩
  by_contra u
  obtain ⟨i,r,t,_,w⟩ := inner_of (b.parent _ v).issued u
  have m := b.early _ r
  rw [t] at m
  exact m.not_ge (e _ w (b.permits _ r).1)

theorem entrance (p : (M k).live) (a : E.full k) :
    ∃ t x, Notice D L σ t x ∧ E.proportional k x ∧ t ≤ (M k).time ∧
      ∀ m y, Notice D L σ m y → ∀ i, E.together k (R.ofAxis i) → y i ≠ 0 → t ≤ m := by
  obtain ⟨l,g,v,d,e⟩ := b.root p
  have s : E.together k (R.ofAxis (M l).pin) := E.eqv.trans g (b.refines l)
  have y := b.outer_line a d s (b.nonzero v)
  refine ⟨_,_,d.notice,y,e k (E.eqv.refl _) p,?_⟩
  intro m z n i u r
  by_cases h : Outer E L σ k m z
  · obtain ⟨f,_,t⟩ := y
    obtain ⟨g,w,q⟩ := b.outer_line a h u r
    apply (b.parent l v).min _ _ n
    rw [q _ s]
    exact mul_ne_zero w (fun j => b.nonzero v (by rw [t _ s,j,mul_zero]))
  obtain ⟨j,l,t,_,w⟩ := inner_of n h
  exact (e _ w (b.permits _ l).1).trans ((b.early _ l).le.trans_eq t)

end Frame

/-! Raise a candidate's group only when a confirmed direction earlier than its parent touches the candidate. In that case the old parent must be internal and is safe to merge. -/
section

def Pressure (D : Family F I U) (R : Hubs D H) (M : Table F H I)
    (L : Posted F I) (σ : I → ℕ) (i : I) :=
  ∃ n y, Notice D L σ n y ∧ n < (M (R.ofAxis i)).time ∧ y i ≠ 0

namespace Frame
variable (b : Frame E M L σ)
include b

theorem full_input (p : R.permits M i) (l : Notice D L σ t x)
    (a : x i ≠ 0) : E.full (R.ofAxis i) := by
  by_contra h
  have e := p.2
  rw [ite_eq_right (mt (b.large _) h)] at e
  exact a ((congrArg x e).trans ((b.signal l).hub _ h))

theorem through_parent (p : R.permits M i) (d : Pressure D R M L σ i) :
    E.full (R.ofAxis i) ∧ ∃ j, L.used j ∧ σ j = (M (R.ofAxis i)).time ∧
      E.together (R.ofAxis i) (R.ofAxis j) := by
  obtain ⟨n,y,a,m,u⟩ := d
  have w := b.full_input p a u
  refine ⟨w,?_⟩
  let k := R.ofAxis i
  have v := b.parent k p.1
  by_cases f : Outer E L σ k (M k).time (M k).entry
  · obtain ⟨t,x,r,h,_,s⟩ := b.entrance p.1 w
    have l : t < (M k).time := (s n y a i (E.eqv.refl _) u).trans_lt m
    have b₀ : E.together k (R.ofAxis (M k).pin) := b.refines k
    obtain ⟨c,_,e⟩ := b.outer_line w f b₀ v.hit
    obtain ⟨g,q,h⟩ := h
    apply False.elim
    apply l.not_ge
    apply v.min _ _ r
    rw [h _ b₀]
    exact mul_ne_zero q (fun t => v.hit (by rw [e _ b₀,t,mul_zero]))
  obtain ⟨j,u,t,_,r⟩ := inner_of v.issued f
  exact ⟨j,u,t,r⟩

theorem can_rise (p : R.permits M i) (d : Pressure D R M L σ i) :
    ∃ j, L.used j ∧ σ j = (M (R.ofAxis i)).time ∧
    (M (R.ofAxis j)).time < (M (R.ofAxis i)).time := by
  obtain ⟨_,j,u,t,_⟩ := b.through_parent p d
  exact ⟨j,u,t,(b.early j u).trans_eq t⟩

end Frame

end

end Delayed

end NR53.Skew.Hubs
