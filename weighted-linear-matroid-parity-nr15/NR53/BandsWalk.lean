import NR53.BandsOpen
import NR53.BandsInstall

/-! The recorded inheritance rule is invariant under a whole one-source traversal, with arbitrarily many openings and pushes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}

def Ordered (n : ℕ) (x : Cabinet F) :=
  ∀ i : Fin n, Tree (side (small n x.1.1.1.1.1.2)) (piles n x)
    {j | currentPin n x j = currentPin n x i} (currentPin n x i)

theorem neat (a : InputOK R x.1.1.1.1) :
    Ordered n x ↔ Forest R (piles n x) (side (small n x.1.1.1.1.1.2)) := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [Ordered,e]
  rw [(printed a).1]
  unfold Wedge.home
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem Ordered.hop (b : Ordered n x) (w : Look R x P) : Ordered n (hopBack x) := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have d := w.state.root.data
  have v : Forest (startHubs R x.1.1) (piles n x) (side (small n (litData x.1.1).1.2)) :=
    (neat d).mp b
  have g := w.state.root.lit
  have a : Sticky w.guide (litData x.1.1).1.2 := guided_sticky g w.view
  have l (i) : side (small n (litData x.1.1).1.2) i = true ↔ i.val < (litData x.1.1).1.2 :=
    by simp [side,small]
  have m : (startHubs R x.1.1).NoInside (trimmed D x.1.1.1.2).B := by
    intro i j r
    have u := w.state.clean i j r
    simp [trimmed,tightMatrix,matrix_at,u]
  have q : Forest w.parts w.stored (side (small n x.1.1.1.1.1.2)) :=
    v.keep w.guide x.1.1.1.1 a l g.color g.mono m g.color D.form D.c
  apply (neat w.next.root.data).mpr
  rw [StepView.newpile w]
  exact q.release w.peel

theorem Ordered.walk (b : Ordered n x) (u : Walk R x P y) : Ordered n y := by
  induction u with
  | stop => exact b
  | step w _ ih => exact ih (b.hop w)

theorem initial (a : InputOK R x.1.1.1.1) (b : Function.Injective R.tag)
    (e : ∀ i, (piles n x i).2.1 = 0) : Ordered n x :=
  (neat a).mpr (fun k => Tree.flat (R.own k) (slim_binary b _ k) (fun i _ => e i))

end NR53.Phys.Bands
