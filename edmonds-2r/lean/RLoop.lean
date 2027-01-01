import RBuild

/-! # Tabulation and scans over index domains -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
variable {E : Type} {γ : Env E} {I J X : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)]
    {R : ∀ w, Image (X w)}

def Index.ofAddress (I : E → Type) [∀ w, Ix (I w)]
    (i : ∀ w, Fin (Ix.size (I w))) (h : Num γ (fun w => (i w).val)) :
    Index γ (fun w => (Ix.equiv (I := I w)).symm (i w)) := by
  refine h.congr ?_
  intro w
  simp only [Equiv.apply_symm_apply]

namespace Makes

def tab {f : ∀ w, I w → Job (X w)} (hi : Width γ I)
    (h : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (i : ∀ w, I (σ w)), Index δ i →
        Makes δ (fun w => f (σ w) (i w)) (fun w => R (σ w))) :
    Makes γ (fun w => Job.tab (f w)) (fun w => vec (R w)) := by
  unfold Job.tab
  refine (build (R := R) (f := fun w i => f w (Ix.equiv.symm i)) hi ?_).bind ?_
  · intro D δ σ s i hidx
    exact h s _ (Index.ofAddress _ i hidx)
  · intro D δ σ _ x hx
    refine Makes.pure (hx.weaken ?_)
    exact fun w _ hv i => hv.2 (Ix.equiv i)

def matrix {f : ∀ w, I w → J w → Job Slot} (hi : Width γ I) (hj : Width γ J)
    (h : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (i : ∀ w, I (σ w)) (j : ∀ w, J (σ w)), Index δ i → Index δ j →
        Makes δ (fun w => f (σ w) (i w) (j w)) (fun _ => wire)) :
    Makes γ (fun w => Job.matrix (f w)) (fun _ => mat) := by
  unfold Job.matrix
  refine (tab (f := fun w a => f w a.1 a.2) (R := fun _ => wire) (hi.prod hj) ?_).bind ?_
  · intro D δ σ s a ha
    exact h s _ _ (ha.fst (hj.sub s)) (ha.snd (hj.sub s))
  · intro D δ σ _ x hx
    refine Makes.pure (hx.weaken ?_)
    exact fun w _ hv i j => hv (i,j)

def scan {f : ∀ w, I w → Job (Option (X w))} (hi : Width γ I)
    (h : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (i : ∀ w, I (σ w)), Index δ i →
        Makes δ (fun w => f (σ w) (i w)) (fun w => opt (R (σ w)))) :
    Makes γ (fun w => Job.scan (f w)) (fun w => opt (R w)) := by
  refine Makes.loop (Y := fun w k => PLift (k ≤ Ix.size (I w)))
    (fun w k x => Job.search (fun i => f w (Ix.equiv.symm i)) k x.down)
    (fun _ _ _ _ => True) hi (fun _ => ⟨le_rfl⟩) (Reads.any γ) ?_ ?_
  · intro D δ σ _ a _
    simp only [Job.search]
    exact Makes.pure Reads.none
  · intro D δ σ s k hk a _
    simp only [Job.search]
    refine Begin.start ?_
    let i := fun j => (⟨k j,(a j).down⟩ : Fin (Ix.size (I (σ j))))
    refine Part.bind (h s _ (Index.ofAddress _ i hk)) ?_
    intro B β ρ t b hb
    refine Part.option hb ?_ ?_
    · intro C χ τ u e
      simp only [e]
      refine Part.resume (fun j => ⟨Nat.le_of_succ_le (a (ρ (τ j))).down⟩)
        (Reads.any _) ?_
      exact fun _ => rfl
    · intro C χ τ u y e hy
      simp only [e]
      exact Part.done (Reads.some hy)

def every {f : ∀ w, I w → Job Bool} (hi : Width γ I)
    (h : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (i : ∀ w, I (σ w)), Index δ i →
        Makes δ (fun w => f (σ w) (i w)) (fun _ => bit)) :
    Makes γ (fun w => Job.every (f w)) (fun _ => bit) := by
  unfold Job.every
  refine (scan (X := fun _ => Unit) (R := fun _ _ _ => True) (f := fun w i => do
    let b ← f w i
    return if b then none else some ()) hi ?_).bind ?_
  · intro D δ σ s i hidx
    refine (h s i hidx).bind ?_
    intro B β ρ t b hb
    refine Makes.pure ?_
    exact Bit.ite (R := fun _ => opt (fun (_ : Unit) _ => True)) hb
      Reads.none (Reads.some (Reads.any _))
  · intro D δ σ s x hx
    exact Makes.pure hx.isNone
end Makes
end SymbolicRank.Indexed
