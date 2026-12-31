import NR53.DelayedReverse
import NR53.ProjectNormalize
import NR53.AllPasses

/-! Delayed activation. Times name the source or the actual previously committed direction. Earliest contact refers only to the designated passive axis. No assertion about any unactivated part is required. -/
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

def Notice (D : Family F I U) (L : Posted F I) (σ : I → ℕ) (t : ℕ) (x : I → F) :=
  (t = 1 ∧ x = D.c) ∨ ∃ j, L.used j ∧ σ j = t ∧ x = D.B *ᵥ L.v j

structure First (D : Family F I U) (L : Posted F I) (σ : I → ℕ) (i : I)
    (t : ℕ) (x : I → F) : Prop where
  issued : Notice D L σ t x
  hit : x i ≠ 0
  min : ∀ m y, Notice D L σ m y → y i ≠ 0 → t ≤ m

structure Sheet (E : R.Resolution) (M : Table F H I) : Prop where
  anchor : ∀ k, M (R.leader M k) = M k
  alone : ∀ k, ¬(M k).wide → R.leader M k = k
  touched : ∀ k, (M k).wide → (M k).live
  distinct : ∀ k, (M k).live → ¬(M k).wide → R.hub k ≠ (M k).pin
  refines : ∀ k, E.together k (R.leader M k)
  bright : ∀ k, (M k).live → ¬E.dark k
  large : ∀ k, (M k).wide → E.full k

structure Book (E : R.Resolution) (L : Posted F I) (σ : I → ℕ) : Prop where
  order : ∀ i, L.used i → 1 < σ i
  unique : Set.InjOn σ {i | L.used i}
  space : ∀ i, L.used i → L.v i ∈ R.W univ D.c
  basis : L.Complete
  sparse : Guide.Sparse L

structure Frame (E : R.Resolution) (M : Table F H I) (L : Posted F I)
    (σ : I → ℕ) : Prop extends Sheet E M, Book E L σ where
  parent : ∀ k, (M k).live → First D L σ (M k).pin (M k).time (M k).entry
  permits : ∀ i, L.used i → R.permits M i
  early : ∀ i, L.used i → (M (R.ofAxis i)).time < σ i
  inner : ∀ i, L.used i → ∀ j, L.v i j ≠ 0 → M (R.ofAxis j) = M (R.ofAxis i)
  narrow : ∀ i, L.used i → ¬(M (R.ofAxis i)).wide → L.v i = axis F i
  linked : ∀ i, L.used i → ∀ j, L.used j → L.v i ⬝ᵥ D.B *ᵥ L.v j ≠ 0 →
    M (R.ofAxis i) = M (R.ofAxis j)

theorem start (E : R.Resolution) :
    Frame E R.blank Posted.nil (fun _ => 0) := by
  have e := empty_board E
  refine ⟨⟨e.anchor,e.alone,e.touched,fun _ t => False.elim (Nat.lt_irrefl _ t),
    e.refines,e.bright,e.large⟩,⟨fun _ t => False.elim t,fun _ t => False.elim t,
    fun _ t => False.elim t,(Ledger.initial E).basis,Guide.sparse_nil⟩,
    fun _ t => False.elim (Nat.lt_irrefl _ t),?_,?_,?_,?_,?_⟩
  all_goals exact fun _ t => False.elim t

/-! Consequences of the group and stamp invariants independent of when an activation takes place. -/
section

namespace Sheet
variable (b : Sheet E M)
include b

theorem same (p : M k = M l) : E.together k l := by
  have e : R.leader M k = R.leader M l := congrArg (fun z : Cell F I => R.ofAxis z.pin) p
  exact E.eqv.trans (b.refines k) (e.symm ▸ E.eqv.symm (b.refines l))

theorem eq (p : R.leader M k = R.leader M l) : M k = M l :=
  (b.anchor k).symm.trans ((congrArg M p).trans (b.anchor l))

theorem pin_eq (p : (M k).pin = (M l).pin) : M k = M l :=
  b.eq (congrArg R.ofAxis p)

theorem passive (k : H) : ¬R.permits M (M k).pin := by
  intro a
  have e : M (R.ofAxis (M k).pin) = M k := b.anchor k
  simp only [permits,e] at a
  by_cases u : (M k).wide
  · have h := a.2
    rw [ite_eq_left u] at h
    exact h rfl
  · have p := a.2
    rw [ite_eq_right u,show R.ofAxis (M k).pin = k from b.alone _ u] at p
    exact b.distinct _ a.1 u p.symm

theorem dead (q : ¬(M k).live) (e : M k = M l) : k = l := by
  have a : ¬(M k).wide := mt (b.touched k) q
  have d : R.leader M k = R.leader M l :=
    congrArg (fun z : Cell F I => R.ofAxis z.pin) e
  rw [b.alone _ a,b.alone _ (by rwa [← e])] at d
  exact d

theorem supports (i : I) (j : I) (m : R.ray M i j ≠ 0) :
    M (R.ofAxis j) = M (R.ofAxis i) := by
  by_contra h
  have q : j ≠ i := by rintro rfl;exact h rfl
  have p : j ≠ (M (R.ofAxis i)).pin := fun e => h (by rw [e];exact b.anchor _)
  exact m (by simp [ray,Cell.fix,axis,q,p])

end Sheet

namespace Book
variable (b : Book E L σ)
include b

theorem notice_unique (u : Notice D L σ t x) (v : Notice D L σ t y) : x = y := by
  rcases u with ⟨rfl,rfl⟩|⟨i,a,rfl,rfl⟩
  · rcases v with ⟨_,rfl⟩|⟨j,e,h,_⟩
    · rfl
    · exact ((b.order _ e).ne h.symm).elim
  · rcases v with ⟨e,_⟩|⟨j,e,h,rfl⟩
    · exact ((b.order _ a).ne e.symm).elim
    · rw [b.unique e a h]

theorem pos (h : Notice D L σ t x) : 0 < t := by
  rcases h with ⟨rfl,_⟩|⟨i,a,rfl,_⟩
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one.trans (b.order _ a)

theorem source (h : L.used i) : D.c ⬝ᵥ L.v i = 0 := E.source _ (b.space _ h)

end Book

end

end Delayed

end NR53.Skew.Hubs
