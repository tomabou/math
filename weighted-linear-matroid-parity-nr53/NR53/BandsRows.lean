import NR53.BandsBound
import NR53.BandsWalk

/-! A uniform row bound for the pivots of all recorded non-binary branches of an actual cabinet. The statement depends only on the arrays. -/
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

def upper (n : ℕ) (x : Cabinet F) :=
  let m := x.1.1.1.1.1.2
  let γ := side (small n m)
  ∃ b : Finset (Finset (Fin n) × Fin n), b.card ≤ 4*m+2 ∧
    ∀ (i : Fin n) T a, Seen (piles n x) {j | currentPin n x j = currentPin n x i}
      (currentPin n x i) T a → IndexStack.wide a T → (rows γ T,a) ∈ b

theorem Ordered.bounded (w : Ordered n x) (a : InputOK R x.1.1.1.1) : upper n x := by
  let γ := side (small n x.1.1.1.1.1.2)
  have e : univ.filter (fun i => γ i = true) = small n x.1.1.1.1.1.2 := by
    ext i; simp [γ,side]
  have r := bound ((neat a).mp w)
  rw [e,small_card a.bound] at r
  refine ⟨_,r,?_⟩
  intro i T j v m
  refine in_keys.mpr ⟨T,⟨m,R.ofAxis i,?_⟩,rfl⟩
  have eq : {j | currentPin n x j = currentPin n x i} = {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  rw [eq,(printed a).1] at v
  exact v

end NR53.Phys.Bands
