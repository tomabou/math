import RTinyJobFlags

/-!
# Commands for scalar and pair tests on restricted supports

This module is parametric in the implementation of the movement
routine. The same routine must work in all environments and on every
finite index family, including the local supports created here.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform RankTwo.Interaction

def TinyMoves : Type 1 :=
  ∀ {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
      {r : ∀ w, Network (I w)} {z : ∀ w, I w → Slot},
    Width γ I → N γ r → V γ z →
      Makes γ (fun w => Job.move (r w) (z w)) (fun _ => opt (pair net wire))

namespace Makes

/-- Evaluate a word once. The typed field computation is unchanged,
and the charged interpreter counts the work of constructing the word. -/
def share {E : Type} {γ : Env E} {X : E → Type} {P : E → Word → Prop}
    {p : ∀ w, Job (X w)} {R : ∀ w, Image (X w)} (h : Reads γ P)
    (go : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      Reads δ (fun w => P (σ w)) →
        Makes δ (fun w => p (σ w)) (fun w => R (σ w))) :
    Makes γ p R := by
  exact (Makes.pure (x := fun _ => ()) (R := fun w _ => P w) h).bind
    (f := fun w _ => p w) (fun s _ a => go s a)

variable (moveJob : TinyMoves) {E : Type} {γ : Env E} {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {z : ∀ w, I w → Slot} {i j : ∀ w, I w}
    {W : ∀ w, List (I w)}
include moveJob

def tinyScalarDirect (hI : Width γ I) (hr : N γ r) (hz : V γ z) :
    Makes γ (fun w => Job.tinyScalarDirect (r w) (z w)) (fun _ => bit) := by
  unfold Job.tinyScalarDirect
  refine (moveJob hI hr hz).bind ?_
  intro D δ σ s a ha
  refine option ha ?_ ?_
  · intro Z ζ ρ t e
    simp only [e]
    exact Makes.pure (Bit.const false)
  · intro Z ζ ρ t v e hv
    simp only [e]
    exact nz hv.right

def tinyPairDirect (hI : Width γ I) (hr : N γ r) (hz : V γ z)
    (hi : Index γ i) (hj : Index γ j) :
    Makes γ (fun w => Job.tinyPairDirect (r w) (z w) (i w) (j w))
      (fun _ => shortFlags) := by
  unfold Job.tinyPairDirect
  refine (tinyHnz hr hi hj).bind ?_
  intro D δ σ s old ho
  refine (moveJob (hI.sub s) (hr.sub s) (hz.sub s)).bind ?_
  intro Z ζ ρ t a ha
  refine option ha ?_ ?_
  · intro U η τ k e
    simp only [e]
    exact Makes.pure (Reads.shortFlags (ho.sub (t.trans k)) (Bit.const false) (Bit.const false))
  · intro U η τ k v e hv
    simp only [e]
    have pull := s.trans (t.trans k)
    have width := hI.sub pull
    exact tinyFlags width (hv.left.net width) (hi.sub pull) (hj.sub pull) (ho.sub (t.trans k))

def tinyScalarAt (hr : N γ r) (hz : V γ z) (h : ReadList γ (fun w => (W w).dedup)) :
    Makes γ (fun w => Job.tinyScalarAt (r w) (z w) (W w)) (fun _ => bit) := by
  letI : ∀ w, Ix (Subtype (support (W w))) := fun w => Ix.ofList (W w)
  refine share (h.pack (.refl γ) _ hz) ?_
  intro D δ σ s table
  exact tinyScalarDirect moveJob table.cutWidth ((hr.sub s).cut table) table.cutShift

def tinyPairAt (hr : N γ r) (hz : V γ z) (hi : Index γ i) (hj : Index γ j)
    (h : ReadList γ (fun w => (i w :: j w :: W w).dedup)) :
    Makes γ (fun w => Job.tinyPairAt (r w) (z w) (W w) (i w) (j w))
      (fun _ => shortFlags) := by
  let U := fun w => i w :: j w :: W w
  letI : ∀ w, Ix (Subtype (support (U w))) := fun w => Ix.ofList (U w)
  let a : ∀ w, Subtype (support (U w)) := fun w => ⟨i w,by simp [U,support]⟩
  let b : ∀ w, Subtype (support (U w)) := fun w => ⟨j w,by simp [U,support]⟩
  have endpoints : Reads γ (fun w => both (idx (a w)) (idx (b w))) :=
    (h.idxOf hi).join (h.idxOf hj)
  refine share ((h.pack (.refl γ) _ hz).join endpoints) ?_
  intro D δ σ s data
  have table := data.left
  exact tinyPairDirect moveJob table.cutWidth ((hr.sub s).cut table) table.cutShift
    data.right.left data.right.right

end Makes
end SymbolicRank.Indexed
