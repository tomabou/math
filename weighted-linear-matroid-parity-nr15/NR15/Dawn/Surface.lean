import NR15.Dawn.Label
import NR15.Dune.Dials
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


theorem panel (g : Mask r f) (m : Fits r e z) (t : Groups r.top A)
    (a : currentPin n z = Wedge.home A) (v : Grid F) (R T : ℕ)
    (b : Panel A root (Front.paint n z.1.1) (evalAt n z.1.1.1.2) (piles n z) K M) :
    Panel A root (Front.paint n (turn z v R T e).1.1)
      (evalAt n (turn z v R T e).1.1.1.2) (piles n (turn z v R T e))
      (onChildren (label r f z) K) M := by
  rw [paint_eq m] at b
  rw [m.forward]
  have p := (b.restrict (g.unite a t)).shift r.odd (delta_groups t T)
  rw [show Front.paint n (turn z v R T e).1.1 = r.sign from paint_eq (z:=z) m]
  exact p

theorem quiet_src (g : Mask r f) (d : Internal r.child D) (i : Fin n) (p : f i.val = false) :
    (D *ᵥ r.source) i = 0 := by
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases u : D i j = 0
  · rw [u,zero_mul]
  have y := r.sub _ _ (d _ _ u)
  have t : r.source j = 0 := by
    by_contra k
    have h := (g j).mpr (Layer.supports k).1
    rw [g.up y,h] at p
    contradiction
  rw [t,mul_zero]

theorem place (g : Mask r f) (d : Internal r.child D) (a : Proper n z)
    (w : Prepared (label r f z) (r.delay T) (turn z (quiet f v) R T e) v A P K M root)
    (b : B.c = D *ᵥ r.source) :
    Dune.Placed (label r f z) f (turn z (quiet f v) R T e) A P := by
  refine ⟨⟨w.partition,fun _ _ t => g.up (same t),?_,?_⟩,w.ready⟩
  · intro i j y p
    exact (a _).trans ((congrArg Fin.val (g.off y p)).trans (a _).symm)
  intro i t
  exact (w.ready.root.data.input i).trans ((congrFun b i).trans (quiet_src g d i t))


end NR15.Dawn
