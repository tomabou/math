import NR15.Tier.TdTwo
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}

theorem intact (a : ¬w.opening (w.parts.ofAxis k)) :
    w.peel.pin k = w.guide.stage.pin k ∧ w.peel.coeff k = 0 ∧
    piles n (hopBack x) k = w.stored k := by
  refine ⟨(Released.kept w.peel a).1,?_,?_⟩
  · rw [Peel.coeff,(w.peel.valid _).stays a]
    rfl
  rw [StepView.newpile w,Peel.pile,ite_eq_right a]

theorem undone (a : w.opening (w.parts.ofAxis k)) :
    (piles n x k).top.2.1 = (w.peel.pin k).val ∧
    (piles n x k).top.2.2.1 = w.peel.coeff k ∧
    piles n (hopBack x) k = (piles n x k).pop := by
  have e : (w.stored k).2 = (piles n x k).2 := (StepView.released w k a).2
  have u := ((w.peel.valid _).popped a).points
  have r : (w.stored k).top = (piles n x k).top := by rw [Pile.top,Pile.top,e]
  refine ⟨congrArg (fun z => z.2.1) r.symm |>.trans (u.head k rfl),
    congrArg (fun z => z.2.2.1) r.symm |>.trans (u.coeff k rfl),?_⟩
  rw [StepView.newpile w,Peel.pile,ite_eq_left a,Pile.pop,Pile.pop,r,e]

theorem Two.unary (v : Two w i j m) (a : Tight n x)
    (b : w.opening (w.parts.ofAxis i)) :
    Unary (evalAt n x.1.1.1.2) (piles n x) {k | R.ofAxis k = R.ofAxis i} i := by
  apply (small v.twin w.state a).unit (chain v.twin)
  have y : 0 < (w.stored i).2.1 := ((w.peel.valid _).popped b).points.exists_at i rfl
  rwa [(StepView.released w i b).2] at y

theorem Two.post (v : Two w i j m) (a : Tight n x) :
    w.peel.pin i = i ∧ w.peel.pin j = i := by
  by_cases b : w.opening (w.parts.ofAxis i)
  · have u := v.unary a b
    exact ⟨Fin.ext ((undone b).1.symm.trans (u.pins i rfl)),
      Fin.ext ((undone (k:=j) (by rwa [v.edge])).1.symm.trans (u.pins j v.twin.right))⟩
  have y : w.guide.stage.pin j = w.guide.stage.pin i := congrArg Subtype.val v.edge
  exact ⟨(intact b).1.trans v.pin,(intact (k:=j) (by rwa [v.edge])).1.trans (y.trans v.pin)⟩

theorem Two.firm (v : Two w i j m) (a : Tight n x) : Twin w.peel.hubs i j := by
  refine ⟨(v.post a).1,Subtype.ext ((v.post a).2.trans (v.post a).1.symm),v.twin.diff,?_⟩
  intro k y
  have e : w.peel.pin k = w.peel.pin i := congrArg Subtype.val y
  have z : w.parts.ofAxis k = w.parts.ofAxis i :=
    (w.peel.parent k).symm.trans ((congrArg w.parts.ofAxis e).trans (w.peel.parent i))
  have u : w.guide.stage.pin k = w.guide.stage.pin i := congrArg Subtype.val z
  exact v.twin.only k (v.own _ (w.guide.group.mp (w.guide.joined.mp u.symm)))

end NR15.Chamber
