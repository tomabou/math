import FastLDMI.Meter.Shift
import FastLDMI.Grove.Unit

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

theorem joint_layer (C : Finset V) (m r : V → V) (x : Store V K)
    (d : Decision V K) (u : ℤ) (i j : V) :
    joint (Grove.layer C m x d u) i j = joint (stage r x d u) i j := by
  simp only [joint,Grove.layer,stage,Grove.node,replace]
  by_cases a : rename x d i = rename x d j
  · rw [if_pos a,if_pos a]
    cases w : d.mode (rename x d i) with
    | off | pin => rfl
    | full =>
      simp only
      split
      · rfl
      cases x.nodes (rename x d i) <;> rfl
  rw [if_neg a,if_neg a]

/-- Bound on how much any two coordinates can gain in common branch length. -/
def Shift (C : Finset V) (x y : Store V K) (u : ℤ) :=
  ∀ i ∈ C, ∀ j ∈ C, joint y i j ≤ joint x i j + u

theorem shift_clean (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d) :
    Shift univ x (Grove.clean C P.mate x d 1) 1 := by
  intro i _ j _
  rw [Grove.clean,joint_trim,Grove.next,release_joint (Grove.Unit.interim z w),
    joint_layer C P.mate (subproblem C P).mate]
  exact joint_add (z.change w) i j

theorem Shift.refl (C : Finset V) (x : Store V K) : Shift C x x 0 :=
  fun _ _ _ _ => by rw [add_zero]

theorem Shift.mono {D : Finset V} (z : Shift C x y u) (a : D ⊆ C) : Shift D x y u :=
  fun _ b _ c => z _ (a b) _ (a c)

theorem Shift.trans {w : Store V K} (g : Shift C x y u) (h : Shift C y w l) :
    Shift C x w (u+l) := by
  intro i a j b
  have := g i a j b
  have := h i a j b
  omega


end
end FastLDMI.Meter
