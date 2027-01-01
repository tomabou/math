import FastLDMI.Global.Finder.Vacant
import FastLDMI.Reframe.Main

/-! # The comparison matrix at a branch untouched by a pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

def changeOn (P Q : Input V K) (e : U → V) (L : Matrix V V K) :=
  Table.inBasis (L.submatrix e e) (P.mat.submatrix e e - Q.mat.submatrix e e)

theorem screen_change {A B : Matrix V V K} (u : IsUnit L.det) :
    slide (Table.inBasis L (A - B)) * screen L A = screen L B := by
  rw [screen,screen,← Matrix.mul_assoc,Table.inBasis,← basis_slide u,
    Matrix.mul_assoc,slide_mul,sub_eq_add_neg,add_right_comm,add_neg_cancel,zero_add]

theorem update_of_up {R : Polar.Change U K} (b : Span C e) (u : Face P C h q L)
    (sw : Switch P Q D) (p : ∀ i, C i → i ∉ D) (a : Agrees C q r L M)
    (ord : ∀ i, C i → P.mate i ≠ i)
    (y : Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R X)
    (z : Preserves (r ∘ e) (q ∘ e) R) :
    Update (P.tile e q L) (Q.tile e r M) (changeOn P Q e L) := by
  have d : partOf e D = ∅ := by ext i; simp [partOf_mem,p _ (b.mem i)]
  have w := y.rel
  rw [d,Input.reserve_eq b ord,Input.reserve_eq b (P:=Q) (by rw [sw.mate]; exact ord)] at w
  have m : R = slide (changeOn P Q e L) := by
    have j := w.coord
    rw [turn_empty,Matrix.mul_one,a.tile b Q] at j
    have c : (Q.tile e q L).map = slide (changeOn P Q e L) * (P.tile e q L).map :=
      (screen_change (u.unit b)).symm
    rw [c] at j
    letI := invertibleOfIsUnitDet _ (screen_iso (u.unit b) (skew_sub sw.old e)).unit
    change R * screen _ _ = slide _ * screen _ _ at j
    exact (Matrix.mul_left_inj_of_invertible _).mp j
  rw [m,a.qeq b] at z
  rw [m] at w
  refine ⟨Iso.alt_slide z.toIso,a.qeq b,(slide_filter ..).mp z.filtered,w⟩

end Quiet

end
end FastLDMI.Global.Finder
