import NR53.Board

/-! Each signal reaches *all* still untouched parts to which it
has a nonzero contact. The choice among contacted tips is free. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) {E : R.Resolution} {M : Table F H I}
  {r x : I → F} {k : H}

def Hits (r : I → F) (k : H) := ∃ i, R.ofAxis i = k ∧ r i ≠ 0

structure Picks (r : I → F) (p : H → I) : Prop where
  own : ∀ k, R.Hits r k → R.ofAxis (p k) = k
  hit : ∀ k, R.Hits r k → r (p k) ≠ 0
  prefer : ∀ k, r (R.hub k) ≠ 0 → p k = R.hub k

variable {R}
structure Signal (E : R.Resolution) (M : Table F H I) (r : I → F) : Prop where
  dark : ∀ i, E.dark (R.ofAxis i) → r i = 0
  hub : ∀ k, ¬ E.full k → r (R.hub k) = 0
  fresh : ∀ k, (∀ l, E.together k l → ¬ (M l).live) → E.full k →
    R.Hits r k → E.proportional k r

theorem source (E : R.Resolution) (M) : Signal E M D.c := by
  refine ⟨E.initial,fun _ => E.pivot_input,?_⟩
  rintro k _ a ⟨i,b,u⟩
  apply E.full_signal a _ (by rw [b]; exact E.eqv.refl _) u
  intro x p q
  rw [dotProduct_comm]
  exact E.source _ (E.in_space a p q)

theorem signal (a : (M k).live) (h : E.onPart k x) (v : x ∈ R.W univ D.c) :
    Signal E M (D.B *ᵥ x) := by
  refine ⟨fun i d => E.silent _ d _ v,fun _ d => E.pivot d _ v,?_⟩
  rintro l p b ⟨i,m,q⟩
  have e := E.on_off h (l := l) (fun y => p k y a)
  exact E.full_signal b (E.separate b _ v e) (by rw [m]; exact E.eqv.refl _) q

variable (R)
def ignites (M : Table F H I) (r : I → F) (k : H) := ¬(M k).live ∧ R.Hits r k
def fire (M : Table F H I) (r : I → F) (p : H → I) (n : ℕ) (k : H) : Cell F I :=
  if R.ignites M r k then ⟨p k,n,r (R.hub k) ≠ 0,r⟩ else M k

namespace Board
variable {R} (b : Board E M) {p : H → I} {n : ℕ}
omit [Fintype U] in
theorem stays (h : (M k).live) : R.fire M r p n k = M k :=
  ite_eq_right (fun e => e.1 h)

omit [Fintype U] in
theorem born (a : R.ignites M r k) : R.fire M r p n k = ⟨p k,n,r (R.hub k) ≠ 0,r⟩ :=
  ite_eq_left a

include b in
theorem same_head (q : R.Picks r p) (n : ℕ) (k : H) :
    R.leader (R.fire M r p n) k = R.leader M k := by
  unfold leader fire
  split
  next a => exact (q.own k a.2).trans (b.alone _ (fun h => a.1 (b.touched k h))).symm
  · rfl

end Board
end NR53.Skew.Hubs
