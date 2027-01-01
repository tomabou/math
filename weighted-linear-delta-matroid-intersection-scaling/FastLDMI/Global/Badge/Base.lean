import FastLDMI.Global.Badge.Leaf

/-! # Soundness of the snapshot at a terminal and an ordinary pair -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

namespace Sprout
variable (z : Sprout C h q L X) (t : Alt P.mat) (n : Honest P)
include z t n

theorem point (a : OrdinaryPoint P C h L) : Solved P C h q L X := by
  refine ⟨z.filled ((a.singleton _).mpr rfl)
      (fun _ _ p y _ _ => ((a.singleton _).mp p).trans ((a.singleton _).mp y).symm),?_⟩
  intro W _ _ g s r m
  rw [z.read s m]
  exact ⟨_,Finder.terminal s m t n a⟩

theorem pair (a : Arbor.Pair P C h q L M A) : Solved P C h q L X := by
  refine ⟨z.filled a.hub (fun _ _ p y i j => (((a.two _).mp p).resolve_left i).trans
    (((a.two _).mp y).resolve_left j).symm),?_⟩
  intro W _ _ g s r m
  rw [z.read s m]
  exact ⟨_,Finder.paired s m t n a⟩

end Sprout

theorem leaf_factor (s : Span C e)
    (f : A.submatrix e e * (L.submatrix e e)ᵀ = 1) (m : Span C g) :
    A.submatrix g g * (L.submatrix g g)ᵀ = 1 := by
  obtain ⟨o,u⟩ := m.equiv s
  rw [← show e ∘ o = g from funext u,← submatrix_submatrix,← submatrix_submatrix,
    transpose_submatrix,submatrix_mul_equiv,f]
  ext; simp [Matrix.one_apply]

theorem singleton_factor (a : OrdinaryPoint P C h L) (p : A h h = 1)
    (m : Span C g) : A.submatrix g g * (L.submatrix g g)ᵀ = 1 := by
  let e : Unit → V := fun _ => h
  have r : Span C e :=
    ⟨fun _ _ _ => rfl,fun _ => (a.singleton _).mpr rfl,fun _ w => ⟨(),((a.singleton _).mp w).symm⟩⟩
  apply leaf_factor r _ m
  ext i j; simp [mul_apply,e,a.read,p]

end
end FastLDMI.Global.Badge
