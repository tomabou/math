import NR15.Dawn.Filter
import NR15.Dawn.Surface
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


def lit (f : Mem Bool) (z : Cabinet F) (v : Grid F) (R T : ℕ) (e : Middle.Segment) :=
  turn z (quiet f v) R T e

set_option maxHeartbeats 1450000 in
theorem start (g : Mask r f) (w : Eligible r τ e z v R T K M x) :
    ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (B : Family F (Fin n) U)
      (A : Hubs B H) (P : H → FamilyOut F (Fin n)),
      B.c = x ∧ Prepared (label r f z) (r.delay T)
        (lit f z v R T e) v A P K M (Recording.label τ) := by
  obtain ⟨_,_,_,_,_,A,b,a,t⟩ := w.listed
  have p := panel g w.fit t a (quiet f v) R T b
  obtain ⟨P₀,c⟩ := p.shelves
  have h₀ := input g w.fit w.typed a w.matrix w.take w.mono T
  refine ⟨_,_,inferInstance,inferInstance,_,
    maskedHubs A (onChildren_alt (label r f z) w.matrix.1) x,
    P₀,rfl,w.matrix,⟨⟨h₀,fun i j d => w.cover a _ _ (subsumed d),w.base,p.parity⟩,mask_clean _ _ _,c⟩,
    g.unite a t,fun i j d => (r.constant T (same d)).1,rfl,w.positive,?_,?_,rfl,p.exterior,p.valid⟩
  · intro i
    exact sub_le_self (T:ℤ) (Nat.cast_nonneg _)
  unfold lit
  rw [w.fit.forward]
  exact w.timed


end NR15.Dawn
