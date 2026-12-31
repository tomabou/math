import NR53.UncutBasis

/-! Simultaneous changes of basis on both sides preserve the full pulled-back matrix. The forward map for a normalized group and its inverse are explicit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution} {g : Guide E}
namespace Uncut

def change (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  Matrix.of fun i k => M (axis F i) ⬝ᵥ K *ᵥ M (axis F k)

theorem apply_change (C : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (x y : Fin n → F) :
    x ⬝ᵥ change C M *ᵥ y = M x ⬝ᵥ C *ᵥ M y :=
  Within.pairing (L:=Set.univ) (G:=Set.univ)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => rfl)

theorem left (g : Guide E) (x : Fin n → F) :
    colsMap g.vec (g.forward x) = x := by
  have y : (colsMap g.vec).comp g.forward = LinearMap.id := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change colsMap g.vec (g.forward (axis F i)) = axis F i
    rw [g.entry,map_add,map_smul,colsMap_axis,colsMap_axis,g.undo]
  exact LinearMap.congr_fun y x

def rotate (g : Guide E) (C : Matrix (Fin n) (Fin n) F) := change C (colsMap g.vec)

theorem shift (g : Guide E) (alt : Alt B) (z : Data F)
    (e : ∀ i k : Fin n, edge z i.val k.val = B i k)
    (q : Uncut A root h (Wedge.home R) B C M) (t : ℕ) :
    Uncut A root (Save.record g z h t) g.stage.pin
      (g.outside B) (rotate g C) (g.forward.comp M) := by
  refine ⟨Recording.step g alt z e q.chart,?_,?_⟩
  · intro x y l;apply q.inject
    exact (left g _).symm.trans ((congrArg (colsMap g.vec) l).trans (left g _))
  intro i k
  rw [q.all,rotate,apply_change,LinearMap.comp_apply,LinearMap.comp_apply,left,left]

/-! Restoring all opening parts acts on the full matrix by a single block shear. Its entries within the old parts reappear without copying a saved submatrix. -/
section

theorem pop (z : Peel R s p h P o)
    (q : Uncut A root h (Wedge.home R) D.B C M) (a : NoInside R D.B) :
    ∃ N, Uncut A root z.pile (Wedge.home z.hubs) z.mat (change C z.L) N := by
  obtain ⟨v,r,b⟩ := Released.full_view z q.chart a
  have t : (fun i => colsMap v (axis F i)) = v := funext (colsMap_axis v)
  have l : z.L.comp (colsMap v) = M := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change z.L (colsMap v (axis F i)) = _
    rw [colsMap_axis,← b i]
    rfl
  refine ⟨colsMap v,?_,?_,?_⟩
  · rw [t];exact r
  · intro x y e;apply q.inject;rw [← l];exact congrArg z.L e
  intro i k
  rw [q.all,apply_change,← l]
  rfl

variable [DecidableEq F] {x₀ : Cabinet F}

def jump (w : Look R x₀ P) (C : Matrix (Fin n) (Fin n) F) :=
  change (rotate w.guide C) w.peel.L

theorem transition (w : Look R x₀ P)
    (q : Uncut A root (piles n x₀) (Wedge.home R) D.B C M) :
    ∃ N, Uncut A root (piles n (hopBack x₀)) (Wedge.home w.peel.hubs)
      w.peel.family.B (jump w C) N := by
  have b : Uncut A root w.stored (Wedge.home w.parts) (w.guide.outside D.B)
      (rotate w.guide C) (w.guide.forward.comp M) :=
    q.shift w.guide D.form x₀.1.1.1.1 w.state.root.data.mat (elapsed x₀)
  rw [StepView.newpile w]
  exact pop w.peel b (w.guide.clean D.form D.c)

end

end Uncut

end NR53.Phys
