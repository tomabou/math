import NR15.Tier.TdUnfold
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
open NR53.Repair

theorem axis_tick (w : Look R x P) (k : Fin n) :
    TickMatrix w k = w.guide.vec k + w.peel.coeff k • w.guide.vec (w.guide.stage.pin k) := by
  ext i
  exact unfold_apply w.parts w.peel.coeff (fun j => slide w.guide j i) k

theorem steady (a : ¬w.opening (w.parts.ofAxis k)) : TickMatrix w k = w.guide.vec k := by
  rw [axis_tick,(intact a).2.1,zero_smul,add_zero]

theorem Two.face (v : Two w i j m) : w.guide.stage.pin j = i :=
  (congrArg Subtype.val v.edge).trans v.pin

theorem Two.speeds (v : Two w i j m) :
    w.guide.velocity i = 1 - first m ∧ w.guide.velocity j = 1 - last m := by
  rw [w.guide.speed i,w.guide.speed j,v.foot,v.leg,v.face,v.pin]
  cases v.role <;> simp [first,last,v.twin.diff]

theorem Two.action (v : Two w i j m) (u : Tight n x) (a : Coiled x j s) :
    w.peel.coeff i = 0 ∧
    w.peel.coeff j = if opens s m (elapsed x) then (coil s).2 else 0 := by
  rw [← v.due a]
  by_cases l : w.opening (w.parts.ofAxis i)
  · rw [ite_eq_left l]
    have b := (v.due a).mp l
    exact ⟨(undone l).2.1.symm.trans (v.unary u l).zero,
      (undone (k:=j) (by rwa [v.edge])).2.1.symm.trans (a.top b.1.2).symm⟩
  rw [ite_eq_right l]
  exact ⟨(intact l).2.1,(intact (k:=j) (by rwa [v.edge])).2.1⟩

theorem Two.link (v : Two w i j m) (u : Tight n x) (a : Coiled x j s) :
    Link i j (TickMatrix w) (evalAt n x.1.1.1.2) (evalAt n (hopBack x).1.1.1.2) s m (elapsed x) := by
  obtain ⟨e,y⟩ := v.action u a
  have r : w.guide.vec i = axis F i := by
    rw [w.guide.coeff_pin,v.left,zero_smul,sub_zero]
  rw [peel_price w]
  constructor
  · rw [axis_tick,e,zero_smul,add_zero,r]
  · rw [axis_tick,v.face,r,y,w.guide.coeff_pin,v.face,v.right,axle,sub_smul]
    abel
  · rw [Look.price,Guide.advance,v.speeds.1];rfl
  rw [Look.price,Guide.advance,v.speeds.2];rfl

end NR15.Chamber
