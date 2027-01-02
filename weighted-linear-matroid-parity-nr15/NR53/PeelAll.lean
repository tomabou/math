import NR53.PeelForm
import NR53.ClockInvariant

/-! P.8 simultaneous release and exact transfer of the entire
fee spectrum, using only the invariants on the stored frames. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n}
  {a t : ℕ}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}
namespace Peel
variable [Fintype U] {y : Drive F}
  (z : Peel R (paint n y) (evalAt n y.1.2) h P o) (v : OnRoot R y)
include v

omit [Fintype U] in
theorem same_raw (k : H) :
    Raw (P k) = Raw (SplitForm.emit (S := startHubs R y) (R := startHubs z.hubs y)
      z.split (z.tight v) z.parts z.boss k) := by
  funext w x
  rw [z.backed k]
  apply propext
  constructor
  · rintro ⟨a,⟨b,t,u⟩,e⟩
    exact ⟨b,_,a,t,u,e,rfl⟩
  · rintro ⟨b,_,a,t,q,e,_⟩
    exact ⟨a,⟨b,t,q⟩,e⟩

omit [Fintype U] in
theorem release {b : Stages.Stage (Fin n)}
    (a : Reveals b (startHubs R y) (startHubs z.hubs y) z.boss o)
    {w : Fin n → ℤ} (e : ∀ k, o k → ∀ i, R.ofAxis i = k →
      w i = if R.hub k = i then 1 else -1) :
    Release (startHubs R y) w (Opening.pieces (z.tight v) z.boss) := by
  intro k
  by_cases u : o k
  · right
    have m : Realizes (stretch (evalAt n y.1.2) (R.hub k) 1) (paint n y) (P k)
        (virtuals (startHubs R y) k) := by
      rw [leaves_set]
      exact ((z.valid _).popped u).real
    have t : Shape (startHubs z.hubs y) (evalAt n y.1.2) (paint n y) z.parts :=
      ⟨(z.loaded.shape paint_odd).real,(z.loaded.shape paint_odd).place⟩
    exact Opening.discharge (R := startHubs z.hubs y) (S := startHubs R y)
      (b := supportAt (evalAt n y.1.2) (Wedge.home R) z.coeff) a.parent
      (offset_axis _ _) (z.exact_forms v) t paint_odd (show (0 : ℤ) < 1 by decide) m
      (z.same_raw v k) (e k u)
  · exact Or.inl (z.virtual v a u)

omit v [Fintype U] in
theorem fees [Finite H] (x : Fin n → F) :
    Front.fees z.hubs z.parts (z.ray x) = Front.fees R P x := by
  have m := z.loaded.shape paint_odd
  symm
  apply z.split.fees (f := z.boss) D.c x _ (m.central paint_odd) z.backed
  intro k w b a y r
  exact (m.place _ r).more (fun i u => (z.belongs i).symm.trans (congrArg z.boss u))

end Peel
end NR53.Front
